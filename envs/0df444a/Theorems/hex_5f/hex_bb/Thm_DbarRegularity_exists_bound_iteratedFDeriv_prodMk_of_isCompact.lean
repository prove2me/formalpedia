-- Prove2me | Theorems.hex_5f.hex_bb.Thm_DbarRegularity_exists_bound_iteratedFDeriv_prodMk_of_isCompact
-- name    : DbarRegularity.exists_bound_iteratedFDeriv_prodMk_of_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:30:06.2423+00:00
-- url     : https://prove2.me/theorems/5fbb5f0f-acae-562c-9a35-bea0163934b9
-- title:
--   Uniform bounds for partial derivatives near a compact slice
-- statement:
--   Let $Z,E,G$ be real normed spaces, $U\subseteq Z\times E$ open, $f:Z\times E\to G$ of class $C^n$ on $U$ ($n\in\mathbb N$), $K\subseteq Z$ compact and $x_0\in E$ with $K\times\{x_0\}\subseteq U$. Then there are $\delta>0$ and $M$ such that, for every $z\in K$, every $x$ with $\|x-x_0\|<\delta$ and every $m\le n$, the $m$-th derivative of $y\mapsto f(z,y)$ at $x$ has norm at most $M$.
--
--   Role: uniform derivative bounds in a parameter-dependent setting where only the parameter set is compact (the second factor $E$ may be infinite-dimensional).
--
--   **Formalization Note**: the derivative is the global `iteratedFDeriv ℝ m (fun y => f (z, y)) x`, "$C^n$ on $U$" is `ContDiffOn ℝ n f U` with `n : ℕ`, and the conclusion is stated for `x ∈ ball x₀ δ`.
-- source:
--   Standard (continuity of derivatives, compactness and the tube lemma)

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

namespace DbarRegularity

open Metric Set

/-- Uniform bounds for the partial derivatives in the second variable near a compact slice. Let `f` be
`Cⁿ` on an open set `U ⊆ Z × E`, `K ⊆ Z` compact and `x₀ ∈ E` with `K × {x₀} ⊆ U`. Then for some
`δ > 0` and `M`, the derivatives of order `≤ n` of `y ↦ f (z, y)` are bounded by `M` on `ball x₀ δ`,
for every `z ∈ K`. -/
theorem exists_bound_iteratedFDeriv_prodMk_of_isCompact {Z E G : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (U : Set (Z × E)) (hU : IsOpen U) (n : ℕ) (f : Z × E → G)
    (hf : ContDiffOn ℝ n f U) (K : Set Z) (hK : IsCompact K) (x₀ : E)
    (hKU : ∀ z ∈ K, (z, x₀) ∈ U) :
    ∃ δ > 0, ∃ M : ℝ, ∀ z ∈ K, ∀ x ∈ ball x₀ δ, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (fun y => f (z, y)) x‖ ≤ M := by
  sorry

end DbarRegularity
