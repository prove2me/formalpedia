-- Prove2me | Theorems.hex_81.hex_88.Thm_DbarRegularity_exists_bound_iteratedFDerivWithin_of_isCompact
-- name    : DbarRegularity.exists_bound_iteratedFDerivWithin_of_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T11:11:09.27648+00:00
-- url     : https://prove2.me/theorems/81886086-4ebf-590a-a1b9-89e13c0f476f
-- title:
--   Uniform bounds for the derivatives of a C^n map on a compact set
-- statement:
--   Let $E,F$ be real normed spaces, $s\subseteq E$ a set of unique differentiability, $n\in\mathbb N$, and $f:E\to F$ of class $C^n$ on $s$. If $K\subseteq s$ is compact, there is a constant $M$ such that
--   $$\|D^m_s f(x)\|\le M\qquad\text{for all }x\in K\text{ and }m\le n,$$
--   where $D^m_s f$ is the $m$-th derivative of $f$ within $s$.
--
--   Role: a uniform bound for the derivatives of maps that are smooth only up to the boundary of a closed domain (for example on $\overline{\mathbb D}\times B(0,r)$); used for derivative bounds of the Cauchy-Riemann operator in a chart in the Lemma 3.5 tree.
--
--   **Formalization Note**: $D^m_sf$ is `iteratedFDerivWithin ℝ m f s`, "$C^n$ on $s$" is `ContDiffOn ℝ n f s`, unique differentiability is `UniqueDiffOn ℝ s`.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

namespace DbarRegularity

/-- Uniform bounds for the derivatives of a `Cⁿ` map on a compact set. If `f` is `Cⁿ` on a set `s` of
unique differentiability and `K ⊆ s` is compact, then the within-derivatives of `f` along `s` of order
`≤ n` are bounded on `K` by a single constant. -/
theorem exists_bound_iteratedFDerivWithin_of_isCompact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set E) (hs : UniqueDiffOn ℝ s)
    (n : ℕ) (f : E → F) (hf : ContDiffOn ℝ n f s) (K : Set E) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ M : ℝ, ∀ x ∈ K, ∀ m ≤ n, ‖iteratedFDerivWithin ℝ m f s x‖ ≤ M := by
  sorry

end DbarRegularity
