# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximal algebraic connectivity of paths with fixed total effective resistance

## Original statement

    For every integer $n\ge 5$, determine the supremum of the algebraic connectivity of the path $P_n$ among all positive edge conductances $c=(c_1,\ldots,c_{n-1})$ satisfying $R(c)=R_0$. Determine whether the optimum is attained and identify all conductance assignments that attain it.
    
    The Lean target states the explicit answer. Set $s_i=\sqrt{i(n-i)}$ for $0\le i\le n$ and define
    $$
    M_n=\frac{\sum_{j=1}^{n}(s_j-s_{j-1})^2}{R_0},
    \qquad
    c_i^*=\frac{M_n s_i}{2s_i-s_{i-1}-s_{i+1}}
    \quad (1\le i<n).
    $$
    
    Prove that $c^*$ is positive and feasible, that $\lambda_2(c^*)=M_n$, and that every feasible $c$ satisfies $\lambda_2(c)\le M_n$, with equality if and only if $c=c^*$.

## Source or original work

    Alonso Cruz Ortega and Federico Menéndez-Conde pose the fixed-resistance optimization in the final paragraph of the introduction on page two. They normalize the constraint in equation three on page seven and treat the paths with three and four vertices. The formula in this target comes from an independent derivation for general paths.

## Definitions and assumptions

    The vertices of $P_n$ are ordered along the path, and $c_i>0$ is the conductance of the edge from vertex $i$ to vertex $i+1$. Let $R(c)$ be the sum of the effective resistances over all unordered pairs of distinct vertices. Each edge lies between $i(n-i)$ such pairs, and the resistances of the edges along a path add. Consequently,
    $$
    R(c)=\sum_{i=1}^{n-1}\frac{i(n-i)}{c_i},
    \qquad R_0=R(1,\ldots,1)=\sum_{i=1}^{n-1}i(n-i).
    $$
    
    The algebraic connectivity $\lambda_2(c)$ is the second-smallest eigenvalue of the weighted Laplacian. Equivalently,
    $$
    \lambda_2(c)=\min_{\substack{x\in\mathbb R^n\\ \sum_{j=1}^{n}x_j=0\\ \sum_{j=1}^{n}x_j^2=1}}
    \sum_{i=1}^{n-1}c_i(x_i-x_{i+1})^2 .
    $$
