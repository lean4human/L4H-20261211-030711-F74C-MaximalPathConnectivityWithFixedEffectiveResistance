import Target

private def pairsAcross (m k : ℕ) : ℝ :=
  (k : ℝ) * ((m : ℝ) + 1 - (k : ℝ))

private noncomputable def cutVal (m k : ℕ) : ℝ :=
  Real.sqrt (pairsAcross m k)

private noncomputable def diffVal (m : ℕ) (v : Fin (m + 1)) : ℝ :=
  cutVal m (v.val + 1) - cutVal m v.val

private lemma pairsAcross_zero (m : ℕ) : pairsAcross m 0 = 0 := by
  simp [pairsAcross]

private lemma pairsAcross_top (m : ℕ) : pairsAcross m (m + 1) = 0 := by
  unfold pairsAcross
  push_cast
  ring

private lemma cutVal_zero (m : ℕ) : cutVal m 0 = 0 := by
  simp [cutVal, pairsAcross_zero]

private lemma cutVal_top (m : ℕ) : cutVal m (m + 1) = 0 := by
  simp [cutVal, pairsAcross_top]

private lemma pairsAcross_nonneg (m k : ℕ) (hk : k ≤ m + 1) : 0 ≤ pairsAcross m k := by
  unfold pairsAcross
  have hk' : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
  have h1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h2 : (0 : ℝ) ≤ (m : ℝ) + 1 - (k : ℝ) := by linarith
  exact mul_nonneg h1 h2

private lemma pairsAcross_pos (m k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m) : 0 < pairsAcross m k := by
  unfold pairsAcross
  have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk2
  have h2 : (0 : ℝ) < (m : ℝ) + 1 - (k : ℝ) := by linarith
  exact mul_pos h1 h2

private lemma cutVal_sq (m k : ℕ) (hk : k ≤ m + 1) : (cutVal m k) ^ 2 = pairsAcross m k :=
  Real.sq_sqrt (pairsAcross_nonneg m k hk)

private lemma cutVal_pos (m k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m) : 0 < cutVal m k :=
  Real.sqrt_pos.mpr (pairsAcross_pos m k hk1 hk2)

private lemma diffVal_step_pos (m : ℕ) (i : Fin m) :
    0 < diffVal m i.castSucc - diffVal m i.succ := by
  unfold diffVal
  simp only [Fin.val_castSucc, Fin.val_succ]
  set k := i.val + 1
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ m := by omega
  have hgoal : cutVal m i.val + cutVal m (k + 1) < 2 * cutVal m k := by
    have hnonneg : 0 ≤ cutVal m i.val + cutVal m (k + 1) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hpos : 0 ≤ 2 * cutVal m k := by
      have := Real.sqrt_nonneg (pairsAcross m k)
      unfold cutVal
      linarith
    have hsq1 : (cutVal m i.val) ^ 2 = pairsAcross m i.val := cutVal_sq m i.val (by omega)
    have hsq2 : (cutVal m (k + 1)) ^ 2 = pairsAcross m (k + 1) := cutVal_sq m (k + 1) (by omega)
    have hsqk : (cutVal m k) ^ 2 = pairsAcross m k := cutVal_sq m k (by omega)
    have hsum : pairsAcross m i.val + pairsAcross m (k + 1) = 2 * pairsAcross m k - 2 := by
      unfold pairsAcross
      have hk_eq : (k : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast rfl
      push_cast
      rw [hk_eq]
      ring
    have hamgm : 2 * cutVal m i.val * cutVal m (k + 1) ≤
        (cutVal m i.val) ^ 2 + (cutVal m (k + 1)) ^ 2 := by
      nlinarith [sq_nonneg (cutVal m i.val - cutVal m (k + 1))]
    have hsqlt : (cutVal m i.val + cutVal m (k + 1)) ^ 2 < (2 * cutVal m k) ^ 2 := by
      nlinarith
    nlinarith
  linarith

private lemma sum_diffVal (m : ℕ) : Finset.univ.sum (diffVal m) = 0 := by
  unfold diffVal
  rw [Fin.sum_univ_eq_sum_range (fun k => cutVal m (k + 1) - cutVal m k) (m + 1)]
  rw [Finset.sum_range_sub (fun k => cutVal m k) (m + 1)]
  rw [cutVal_top, cutVal_zero, sub_self]

private lemma sum_diffVal_sq_pos (m : ℕ) (hm : 1 ≤ m) :
    0 < Finset.univ.sum (fun v : Fin (m + 1) => (diffVal m v) ^ 2) := by
  have h0 : 0 < (diffVal m ⟨0, by omega⟩) ^ 2 := by
    have hd : diffVal m ⟨0, by omega⟩ = cutVal m 1 := by
      simp [diffVal, cutVal_zero]
    rw [hd]
    exact sq_pos_of_pos (cutVal_pos m 1 le_rfl hm)
  exact lt_of_lt_of_le h0
    (Finset.single_le_sum (fun v _ => sq_nonneg (diffVal m v)) (Finset.mem_univ _))

private lemma sum_by_parts (m : ℕ) (x : Fin (m + 1) → ℝ) (w : ℕ → ℝ)
    (hw0 : w 0 = 0) (hwtop : w (m + 1) = 0) :
    Finset.univ.sum (fun v : Fin (m + 1) => x v * (w (v.val + 1) - w v.val)) =
      Finset.univ.sum (fun i : Fin m => w (i.val + 1) * (x i.castSucc - x i.succ)) := by
  have h1 : Finset.univ.sum (fun v : Fin (m + 1) => x v * (w (v.val + 1) - w v.val)) =
      Finset.univ.sum (fun v : Fin (m + 1) => x v * w (v.val + 1)) -
        Finset.univ.sum (fun v : Fin (m + 1) => x v * w v.val) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [h1]
  rw [Fin.sum_univ_castSucc (f := fun v : Fin (m + 1) => x v * w (v.val + 1))]
  rw [Fin.sum_univ_succ (f := fun v : Fin (m + 1) => x v * w v.val)]
  simp only [Fin.val_last, hwtop, mul_zero, add_zero, Fin.val_zero, hw0, zero_add,
    Fin.val_castSucc, Fin.val_succ]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

private lemma partial_sum_sq_ge (m : ℕ) (x : Fin (m + 1) → ℝ)
    (hxsum : Finset.univ.sum x = 0) :
    let P : ℕ → ℝ := fun k =>
      (Finset.range k).sum (fun j => if h : j < m + 1 then x ⟨j, h⟩ else 0)
    Finset.univ.sum (fun i : Fin m =>
      ((diffVal m i.castSucc - diffVal m i.succ) / cutVal m (i.val + 1)) * (P (i.val + 1)) ^ 2) ≤
      Finset.univ.sum (fun v : Fin (m + 1) => (x v) ^ 2) := by
  intro P
  let w : ℕ → ℝ := cutVal m
  let t : ℕ → ℝ := fun k => if w k = 0 then 0 else P k / w k
  have hP0 : P 0 = 0 := by simp [P]
  have hPtop : P (m + 1) = 0 := by
    have heq : P (m + 1) = Finset.univ.sum x := by
      dsimp [P]
      rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m + 1 then x ⟨j, h⟩ else 0) (m + 1)]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [v.isLt]
    rw [heq, hxsum]
  have hPeq : ∀ k ≤ m + 1, P k = w k * t k := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; simp [hP0, w, cutVal_zero]
    · by_cases ht : k = m + 1
      · subst ht; simp [hPtop, w, cutVal_top]
      · have hwpos : 0 < w k := cutVal_pos m k (by omega) (by omega)
        have hwne : w k ≠ 0 := ne_of_gt hwpos
        simp [t, hwne, mul_div_cancel₀]
  have hPstep : ∀ v : Fin (m + 1), x v = P (v.val + 1) - P v.val := by
    intro v
    dsimp [P]
    rw [Finset.sum_range_succ]; simp only [v.isLt, ↓reduceDIte]; ring
  let g : ℕ → ℝ := fun k => w k * (t k) ^ 2
  have hg0 : g 0 = 0 := by simp [g, w, cutVal_zero]
  have hgtop : g (m + 1) = 0 := by simp [g, w, cutVal_top]
  have hpt : ∀ v : Fin (m + 1),
      diffVal m v * (g (v.val + 1) - g v.val) ≤ (x v) ^ 2 := by
    intro v
    have hxv : x v = w (v.val + 1) * t (v.val + 1) - w v.val * t v.val := by
      rw [hPstep v, hPeq (v.val + 1) (by omega), hPeq v.val (by omega)]
    rw [hxv]
    have hrem : 0 ≤ w v.val * w (v.val + 1) * (t (v.val + 1) - t v.val) ^ 2 :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)
    have hid : (w (v.val + 1) * t (v.val + 1) - w v.val * t v.val) ^ 2 =
        diffVal m v * (g (v.val + 1) - g v.val) +
          w v.val * w (v.val + 1) * (t (v.val + 1) - t v.val) ^ 2 := by
      dsimp [diffVal, g, w]
      ring
    linarith
  have hsumle : Finset.univ.sum (fun v : Fin (m + 1) => diffVal m v * (g (v.val + 1) - g v.val)) ≤
      Finset.univ.sum (fun v : Fin (m + 1) => (x v) ^ 2) :=
    Finset.sum_le_sum (fun v _ => hpt v)
  rw [sum_by_parts m (diffVal m) g hg0 hgtop] at hsumle
  refine le_trans ?_ hsumle
  refine le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))
  have hwpos : 0 < w (i.val + 1) := cutVal_pos m (i.val + 1) (by omega) (by omega)
  have hwne : w (i.val + 1) ≠ 0 := ne_of_gt hwpos
  dsimp [g, t]
  simp only [hwne, ↓reduceIte]
  have hwne' : cutVal m (i.val + 1) ≠ 0 := hwne
  dsimp [w]
  field_simp [hwne']

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  dsimp only
  set pA : ℕ → ℝ := pairsAcross m
  set cw : ℕ → ℝ := cutVal m
  set dv : Fin (m + 1) → ℝ := diffVal m
  set unitRes : ℝ := Finset.univ.sum (fun i : Fin m => pA (i.val + 1) / (1 : ℝ))
  set sumDvSq : ℝ := Finset.univ.sum (fun v : Fin (m + 1) => (dv v) ^ 2)
  set opt : ℝ := sumDvSq / unitRes
  set cOpt : Fin m → ℝ :=
    fun i => opt * cw (i.val + 1) / (dv i.castSucc - dv i.succ)
  have hunitRes_pos : 0 < unitRes := by
    have h0 : 0 < pA 1 / (1 : ℝ) := by
      rw [div_one]
      exact pairsAcross_pos m 1 le_rfl (by omega)
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum
        (fun i _ => div_nonneg (pairsAcross_nonneg m (i.val + 1) (by omega)) zero_le_one)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
  have hsumDvSq_pos : 0 < sumDvSq := sum_diffVal_sq_pos m (by omega)
  have hopt_pos : 0 < opt := div_pos hsumDvSq_pos hunitRes_pos
  have hcOpt_pos : ∀ i : Fin m, 0 < cOpt i := fun i =>
    div_pos (mul_pos hopt_pos (cutVal_pos m (i.val + 1) (by omega) (by omega)))
      (diffVal_step_pos m i)
  have hsum_cw_diff : Finset.univ.sum (fun i : Fin m => cw (i.val + 1) * (dv i.castSucc - dv i.succ)) =
      sumDvSq := by
    rw [← sum_by_parts m dv cw (cutVal_zero m) (cutVal_top m)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    dsimp [dv, diffVal, cw]
    ring
  have hfeas_cOpt : (∀ i : Fin m, 0 < cOpt i) ∧
      Finset.univ.sum (fun i : Fin m => pA (i.val + 1) / cOpt i) = unitRes := by
    refine ⟨hcOpt_pos, ?_⟩
    have hterm : ∀ i : Fin m,
        pA (i.val + 1) / cOpt i = (cw (i.val + 1) * (dv i.castSucc - dv i.succ)) / opt := by
      intro i
      have hcw_pos : 0 < cw (i.val + 1) := cutVal_pos m (i.val + 1) (by omega) (by omega)
      have hstep_pos : 0 < dv i.castSucc - dv i.succ := diffVal_step_pos m i
      have hsq : (cw (i.val + 1)) ^ 2 = pA (i.val + 1) := cutVal_sq m (i.val + 1) (by omega)
      dsimp [cOpt]
      rw [← hsq]
      field_simp [ne_of_gt hcw_pos, ne_of_gt hstep_pos, ne_of_gt hopt_pos]
    calc Finset.univ.sum (fun i : Fin m => pA (i.val + 1) / cOpt i)
        = Finset.univ.sum (fun i : Fin m => (cw (i.val + 1) * (dv i.castSucc - dv i.succ)) / opt) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (Finset.univ.sum (fun i : Fin m => cw (i.val + 1) * (dv i.castSucc - dv i.succ))) / opt := by
          rw [← Finset.sum_div]
      _ = sumDvSq / opt := by rw [hsum_cw_diff]
      _ = unitRes := by
          dsimp [opt]
          field_simp [ne_of_gt hsumDvSq_pos, ne_of_gt hunitRes_pos]
  let S : (Fin m → ℝ) → Set ℝ := fun c =>
    {a : ℝ | ∃ x : Fin (m + 1) → ℝ,
      Finset.univ.sum x = 0 ∧
      Finset.univ.sum (fun v : Fin (m + 1) => (x v) ^ 2) = 1 ∧
      a = Finset.univ.sum (fun i : Fin m => c i * (x i.castSucc - x i.succ) ^ 2)}
  have hS_bdd : ∀ c : Fin m → ℝ, (∀ i, 0 < c i) → BddBelow (S c) := by
    intro c hc
    refine ⟨0, ?_⟩
    rintro a ⟨x, _, _, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hc i)) (sq_nonneg _))
  have hopt_mem : opt ∈ S cOpt := by
    set s := Real.sqrt sumDvSq
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hsumDvSq_pos
    have hs_sq : s ^ 2 = sumDvSq := Real.sq_sqrt (le_of_lt hsumDvSq_pos)
    refine ⟨fun v => dv v / s, ?_, ?_, ?_⟩
    · rw [← Finset.sum_div, sum_diffVal m, zero_div]
    · have : Finset.univ.sum (fun v : Fin (m + 1) => (dv v / s) ^ 2) = sumDvSq / s ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [div_pow]
      rw [this, hs_sq, div_self (ne_of_gt hsumDvSq_pos)]
    · have hterm : ∀ i : Fin m,
          cOpt i * (dv i.castSucc / s - dv i.succ / s) ^ 2 =
            (opt * (cw (i.val + 1) * (dv i.castSucc - dv i.succ))) / sumDvSq := by
        intro i
        have hstep_pos : 0 < dv i.castSucc - dv i.succ := diffVal_step_pos m i
        dsimp [cOpt]
        rw [← sub_div, div_pow, hs_sq]
        field_simp [ne_of_gt hstep_pos, ne_of_gt hsumDvSq_pos]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div, ← Finset.mul_sum,
        hsum_cw_diff, mul_div_cancel_right₀ _ (ne_of_gt hsumDvSq_pos)]
  have hS_cOpt_ne : (S cOpt).Nonempty := ⟨opt, hopt_mem⟩
  have hac_cOpt : sInf (S cOpt) = opt := by
    apply le_antisymm
    · exact csInf_le (hS_bdd cOpt hcOpt_pos) hopt_mem
    · refine le_csInf hS_cOpt_ne ?_
      rintro a ⟨x, hxsum, hxnorm, rfl⟩
      let P : ℕ → ℝ := fun k =>
        (Finset.range k).sum (fun j => if h : j < m + 1 then x ⟨j, h⟩ else 0)
      have hP0 : P 0 = 0 := by simp [P]
      have hPtop : P (m + 1) = 0 := by
        have heq : P (m + 1) = Finset.univ.sum x := by
          dsimp [P]
          rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m + 1 then x ⟨j, h⟩ else 0) (m + 1)]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp [v.isLt]
        rw [heq, hxsum]
      have hPstep : ∀ v : Fin (m + 1), x v = P (v.val + 1) - P v.val := by
        intro v
        dsimp [P]
        rw [Finset.sum_range_succ]; simp only [v.isLt, ↓reduceDIte]; ring
      have hsum_Px : Finset.univ.sum (fun i : Fin m => P (i.val + 1) * (x i.castSucc - x i.succ)) = 1 := by
        rw [← sum_by_parts m x P hP0 hPtop]
        rw [← hxnorm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [← hPstep v, sq]
      have hge := partial_sum_sq_ge m x hxsum
      rw [hxnorm] at hge
      let A : Fin m → ℝ := fun i =>
        Real.sqrt ((dv i.castSucc - dv i.succ) / cw (i.val + 1)) * P (i.val + 1)
      let B : Fin m → ℝ := fun i =>
        Real.sqrt (cw (i.val + 1) / (dv i.castSucc - dv i.succ)) * (x i.castSucc - x i.succ)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
      have hAB : Finset.univ.sum (fun i : Fin m => A i * B i) = 1 := by
        rw [← hsum_Px]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hcw_pos : 0 < cw (i.val + 1) := cutVal_pos m (i.val + 1) (by omega) (by omega)
        have hstep_pos : 0 < dv i.castSucc - dv i.succ := diffVal_step_pos m i
        dsimp [A, B]
        have hmul : Real.sqrt ((dv i.castSucc - dv i.succ) / cw (i.val + 1)) *
            Real.sqrt (cw (i.val + 1) / (dv i.castSucc - dv i.succ)) = 1 := by
          rw [← Real.sqrt_mul (le_of_lt (div_pos hstep_pos hcw_pos))]
          have : (dv i.castSucc - dv i.succ) / cw (i.val + 1) *
              (cw (i.val + 1) / (dv i.castSucc - dv i.succ)) = 1 := by
            field_simp [ne_of_gt hcw_pos, ne_of_gt hstep_pos]
          rw [this, Real.sqrt_one]
        calc Real.sqrt ((dv i.castSucc - dv i.succ) / cw (i.val + 1)) * P (i.val + 1) *
              (Real.sqrt (cw (i.val + 1) / (dv i.castSucc - dv i.succ)) * (x i.castSucc - x i.succ))
            = (Real.sqrt ((dv i.castSucc - dv i.succ) / cw (i.val + 1)) *
                Real.sqrt (cw (i.val + 1) / (dv i.castSucc - dv i.succ))) *
              (P (i.val + 1) * (x i.castSucc - x i.succ)) := by ring
          _ = P (i.val + 1) * (x i.castSucc - x i.succ) := by rw [hmul, one_mul]
      have hAsq : Finset.univ.sum (fun i : Fin m => (A i) ^ 2) ≤ 1 := by
        refine le_trans (le_of_eq ?_) hge
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hcw_pos : 0 < cw (i.val + 1) := cutVal_pos m (i.val + 1) (by omega) (by omega)
        have hstep_pos : 0 < dv i.castSucc - dv i.succ := diffVal_step_pos m i
        dsimp [A]
        rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos hstep_pos hcw_pos))]
      have hBsq : opt * Finset.univ.sum (fun i : Fin m => (B i) ^ 2) =
          Finset.univ.sum (fun i : Fin m => cOpt i * (x i.castSucc - x i.succ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hcw_pos : 0 < cw (i.val + 1) := cutVal_pos m (i.val + 1) (by omega) (by omega)
        have hstep_pos : 0 < dv i.castSucc - dv i.succ := diffVal_step_pos m i
        dsimp [B, cOpt]
        rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos hcw_pos hstep_pos))]
        ring
      have hBnonneg : 0 ≤ Finset.univ.sum (fun i : Fin m => (B i) ^ 2) :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      rw [hAB, one_pow] at hcs
      have h1leB : 1 ≤ Finset.univ.sum (fun i : Fin m => (B i) ^ 2) := by
        nlinarith
      rw [← hBsq]
      nlinarith
  refine ⟨hfeas_cOpt, hac_cOpt, ?_⟩
  intro c ⟨hc_pos, hc_res_raw⟩
  have hc_res : Finset.univ.sum (fun i : Fin m => pA (i.val + 1) / c i) = unitRes := hc_res_raw
  let u : Fin m → ℝ := fun i => cw (i.val + 1) / c i
  let raw : Fin (m + 1) → ℝ := fun v =>
    - (Finset.range v.val).sum (fun j => if h : j < m then u ⟨j, h⟩ else 0)
  let avg : ℝ := (Finset.univ.sum raw) / ((m : ℝ) + 1)
  let x0 : Fin (m + 1) → ℝ := fun v => raw v - avg
  have hx0_sum : Finset.univ.sum x0 = 0 := by
    dsimp [x0, avg]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hm1]
    ring
  have hx0_step : ∀ i : Fin m, x0 i.castSucc - x0 i.succ = cw (i.val + 1) / c i := by
    intro i
    dsimp [x0, raw, u]
    rw [Finset.sum_range_succ]; simp only [i.isLt, ↓reduceDIte]; ring
  have hx0_energy : Finset.univ.sum (fun i : Fin m => c i * (x0 i.castSucc - x0 i.succ) ^ 2) =
      unitRes := by
    rw [← hc_res]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hx0_step i]
    have hsq : (cw (i.val + 1)) ^ 2 = pA (i.val + 1) := cutVal_sq m (i.val + 1) (by omega)
    rw [div_pow, hsq]
    field_simp [ne_of_gt (hc_pos i)]
  have hx0_dot : Finset.univ.sum (fun v : Fin (m + 1) => x0 v * dv v) = unitRes := by
    have h1 : Finset.univ.sum (fun v : Fin (m + 1) => x0 v * dv v) =
        Finset.univ.sum (fun i : Fin m => cw (i.val + 1) * (x0 i.castSucc - x0 i.succ)) :=
      sum_by_parts m x0 cw (cutVal_zero m) (cutVal_top m)
    rw [h1, ← hc_res]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hx0_step i]
    have hsq : (cw (i.val + 1)) ^ 2 = pA (i.val + 1) := cutVal_sq m (i.val + 1) (by omega)
    rw [mul_div_assoc', ← sq, hsq]
  set normSq : ℝ := Finset.univ.sum (fun v : Fin (m + 1) => (x0 v) ^ 2)
  have hcs : unitRes ^ 2 ≤ normSq * sumDvSq := by
    rw [← hx0_dot]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x0 dv
  have hnormSq_pos : 0 < normSq := by
    nlinarith [sq_pos_of_pos hunitRes_pos]
  have hmem_c : unitRes / normSq ∈ S c := by
    set s := Real.sqrt normSq
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hnormSq_pos
    have hs_sq : s ^ 2 = normSq := Real.sq_sqrt (le_of_lt hnormSq_pos)
    refine ⟨fun v => x0 v / s, ?_, ?_, ?_⟩
    · rw [← Finset.sum_div, hx0_sum, zero_div]
    · have : Finset.univ.sum (fun v : Fin (m + 1) => (x0 v / s) ^ 2) = normSq / s ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [div_pow]
      rw [this, hs_sq, div_self (ne_of_gt hnormSq_pos)]
    · have : Finset.univ.sum (fun i : Fin m => c i * (x0 i.castSucc / s - x0 i.succ / s) ^ 2) =
          (Finset.univ.sum (fun i : Fin m => c i * (x0 i.castSucc - x0 i.succ) ^ 2)) / normSq := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← sub_div, div_pow, hs_sq]
        ring
      rw [this, hx0_energy]
  have hac_le_ratio : sInf (S c) ≤ unitRes / normSq :=
    csInf_le (hS_bdd c hc_pos) hmem_c
  have hratio_le_opt : unitRes / normSq ≤ opt := by
    dsimp [opt]
    rw [div_le_div_iff₀ hnormSq_pos hunitRes_pos]
    nlinarith
  have hac_le_opt : sInf (S c) ≤ opt := le_trans hac_le_ratio hratio_le_opt
  refine ⟨hac_le_opt, ?_⟩
  constructor
  · intro heq_raw
    have heq : sInf (S c) = opt := heq_raw
    have hratio_eq : unitRes / normSq = opt := le_antisymm hratio_le_opt (heq ▸ hac_le_ratio)
    have hnormSq_eq : normSq = unitRes / opt := by
      rw [eq_div_iff (ne_of_gt hopt_pos)]
      have := (div_eq_iff (ne_of_gt hnormSq_pos)).mp hratio_eq
      linarith
    have hsum_zero : Finset.univ.sum (fun v : Fin (m + 1) => (x0 v - (1 / opt) * dv v) ^ 2) = 0 := by
      have hexp : Finset.univ.sum (fun v : Fin (m + 1) => (x0 v - (1 / opt) * dv v) ^ 2) =
          normSq - 2 * (1 / opt) * Finset.univ.sum (fun v : Fin (m + 1) => x0 v * dv v) +
            (1 / opt) ^ 2 * sumDvSq := by
        have h1 : Finset.univ.sum (fun v : Fin (m + 1) => (x0 v - (1 / opt) * dv v) ^ 2) =
            Finset.univ.sum (fun v : Fin (m + 1) =>
              ((x0 v) ^ 2 - 2 * (1 / opt) * (x0 v * dv v)) + (1 / opt) ^ 2 * (dv v) ^ 2) :=
          Finset.sum_congr rfl (fun v _ => by ring)
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hexp, hx0_dot, hnormSq_eq]
      have hsumDvSq_eq : sumDvSq = opt * unitRes := by
        dsimp [opt]
        field_simp [ne_of_gt hunitRes_pos]
      rw [hsumDvSq_eq]
      field_simp [ne_of_gt hopt_pos]
      ring
    have hx0_eq : ∀ v : Fin (m + 1), x0 v = (1 / opt) * dv v := by
      intro v
      have hterm0 : (x0 v - (1 / opt) * dv v) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (fun w _ => sq_nonneg (x0 w - (1 / opt) * dv w)) (Finset.mem_univ v)
        linarith [sq_nonneg (x0 v - (1 / opt) * dv v)]
      have hsub0 : x0 v - (1 / opt) * dv v = 0 := sq_eq_zero_iff.mp hterm0
      linarith
    funext i
    have hstep := hx0_step i
    rw [hx0_eq i.castSucc, hx0_eq i.succ] at hstep
    have hstep_pos : 0 < dv i.castSucc - dv i.succ := diffVal_step_pos m i
    change c i = cOpt i
    dsimp [cOpt]
    have hstep' : cw (i.val + 1) / c i = (dv i.castSucc - dv i.succ) / opt := by
      rw [← hstep]; ring
    rw [eq_div_iff (ne_of_gt hstep_pos)]
    have h1 := (div_eq_div_iff (ne_of_gt (hc_pos i)) (ne_of_gt hopt_pos)).mp hstep'
    linarith
  · intro hceq
    rw [hceq]
    exact hac_cOpt
