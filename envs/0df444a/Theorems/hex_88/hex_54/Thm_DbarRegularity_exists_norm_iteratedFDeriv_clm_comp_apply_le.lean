-- Prove2me | Theorems.hex_88.hex_54.Thm_DbarRegularity_exists_norm_iteratedFDeriv_clm_comp_apply_le
-- name    : DbarRegularity.exists_norm_iteratedFDeriv_clm_comp_apply_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T11:04:35.100753+00:00
-- url     : https://prove2.me/theorems/88540e1e-3195-5735-a410-6791b768016d
-- title:
--   Uniform derivative bounds for operator-valued maps evaluated along fixed maps
-- statement:
--   Let $E,F,G,K$ be real normed spaces, $U\subseteq E$ open, $n\in\mathbb N$, and let $\psi:E\to F$, $u:E\to G$ be $C^n$ on $U$. Assume that on $U$ the derivatives $D^i\psi$ of orders $1\le i\le n$ are bounded in norm by $A$, and the derivatives $D^iu$ of orders $0\le i\le n$ are bounded by $B$. Then there is a constant $c\ge 0$ with the following property: for every $C^n$ map $L:F\to\mathcal L(G,K)$, every $\varepsilon\in\mathbb R$ and every $x\in U$ such that $\|D^iL(\psi(x))\|\le\varepsilon$ for all $i\le n$, one has
--   $$\big\|D^m\big(y\mapsto L(\psi(y))\,u(y)\big)(x)\big\|\le c\,\varepsilon\qquad\text{for all } m\le n .$$
--   The point is that $c$ depends only on $n$, $A$ and $B$, not on $L$.
--
--   Role: used to bound, uniformly over a family of coefficient fields $L$ that are $C^n$-small along the image of $\psi$, the derivatives of the corresponding operator expression; in the Lemma 3.5 tree it controls the dependence of the Cauchy-Riemann operator in a chart on the complex structure.
--
--   **Formalization Note**: $\mathcal L(G,K)$ is `G →L[ℝ] K`, $D^i$ is `iteratedFDeriv ℝ i`, "$C^n$" is `ContDiffOn ℝ n · U` for $\psi,u$ and `ContDiff ℝ n L` for $L$. The bounds on $\psi$ and $u$ are hypotheses at all points of $U$; the bound on $L$ is only required at the single point $\psi(x)$. The constant is produced before $L$, $\varepsilon$ and $x$ are quantified.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace DbarRegularity

/-- Derivative bounds for a family of operator-valued functions evaluated along fixed maps,
uniform in the family. Let `U ⊆ E` be open and `ψ : E → F`, `u : E → G` be `Cⁿ` on `U`, with the
derivatives of `ψ` of orders `1, …, n` bounded by `A` and those of `u` of orders `0, …, n` bounded by
`B` on `U`. Then there is a constant `c ≥ 0` such that, for every `Cⁿ` map `L : F → (G →L[ℝ] K)`, every
`ε` and every `x ∈ U` at which the derivatives of `L` of order `≤ n` at `ψ x` are bounded by `ε`, the
derivatives of order `≤ n` of `y ↦ L (ψ y) (u y)` at `x` are bounded by `c ε`. -/
theorem exists_norm_iteratedFDeriv_clm_comp_apply_le {E F G K : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] (U : Set E) (hU : IsOpen U) (n : ℕ)
    (ψ : E → F) (u : E → G) (hψ : ContDiffOn ℝ n ψ U) (hu : ContDiffOn ℝ n u U) (A B : ℝ)
    (hψb : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i ψ x‖ ≤ A)
    (hub : ∀ x ∈ U, ∀ i ≤ n, ‖iteratedFDeriv ℝ i u x‖ ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L : F → G →L[ℝ] K, ContDiff ℝ n L → ∀ ε : ℝ, ∀ x ∈ U,
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i L (ψ x)‖ ≤ ε) →
      ∀ m ≤ n, ‖iteratedFDeriv ℝ m (fun y => L (ψ y) (u y)) x‖ ≤ c * ε := by
  sorry

end DbarRegularity
