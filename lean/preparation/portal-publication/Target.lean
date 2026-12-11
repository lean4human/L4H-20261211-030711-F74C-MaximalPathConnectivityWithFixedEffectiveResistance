import Mathlib

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let pairsAcross : ℕ → ℝ := fun k => (k : ℝ) * ((m : ℝ) + 1 - (k : ℝ))
    let cut : ℕ → ℝ := fun k => Real.sqrt (pairsAcross k)
    let difference : Fin (m + 1) → ℝ :=
      fun v => cut (v.val + 1) - cut v.val
    let totalResistance : (Fin m → ℝ) → ℝ :=
      fun c => Finset.univ.sum (fun i : Fin m => pairsAcross (i.val + 1) / c i)
    let unitResistance : ℝ := totalResistance (fun _ => 1)
    let feasible : (Fin m → ℝ) → Prop :=
      fun c => (∀ i, 0 < c i) ∧ totalResistance c = unitResistance
    let algebraicConnectivity : (Fin m → ℝ) → ℝ :=
      fun c => sInf {a : ℝ | ∃ x : Fin (m + 1) → ℝ,
        Finset.univ.sum x = 0 ∧
        Finset.univ.sum (fun v => (x v) ^ 2) = 1 ∧
        a = Finset.univ.sum (fun i : Fin m => c i * (x i.castSucc - x i.succ) ^ 2)}
    let optimum : ℝ :=
      Finset.univ.sum (fun v => (difference v) ^ 2) / unitResistance
    let optimizer : Fin m → ℝ :=
      fun i => optimum * cut (i.val + 1) / (difference i.castSucc - difference i.succ)
    feasible optimizer ∧
      algebraicConnectivity optimizer = optimum ∧
      ∀ c : Fin m → ℝ, feasible c →
        algebraicConnectivity c ≤ optimum ∧
          (algebraicConnectivity c = optimum ↔ c = optimizer)
