-- Prove2me | Theorems.hex_58.hex_48.Thm_FiniteEnergyPlane_contDiffOn_of_linearIsometry_comp
-- name    : FiniteEnergyPlane.contDiffOn_of_linearIsometry_comp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:26:01.316538+00:00
-- url     : https://prove2.me/theorems/58489dba-be5e-5b81-aa1b-3662844fba9f
-- title:
--   Smoothness of a map through a linear isometry from a complete space
-- statement:
--   Let $X$, $S$, $E$ be real normed spaces with $S$ complete, let $\iota:S\to E$ be a linear isometry, let $U\subseteq X$ be open and let $G:X\to S$. If $\iota\circ G$ is $C^\infty$ on $U$, then $G$ is $C^\infty$ on $U$.
--
--   Role: a map into a closed subspace (for instance a Sobolev-type subspace of a product of $L^p$ spaces) is smooth as a map into that subspace as soon as it is smooth as a map into the ambient space. Used to state smoothness of nonlinear operators whose values are taken in a closed subspace.
--
--   **Formalization Note** All three spaces live in one universe; smoothness is `ContDiffOn ℝ ∞` and the isometry is a `LinearIsometry` `S →ₗᵢ[ℝ] E`.
-- source:
--   Standard; cf. H. Cartan, Differential Calculus, Hermann 1971, Ch. I

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace FiniteEnergyPlane

open scoped ContDiff

universe u

/-- Smoothness through a linear isometry: if `ι : S →ₗᵢ[ℝ] E` is a linear isometry from a complete
space and `ι ∘ G` is `C^∞` on an open set `U`, then `G` is `C^∞` on `U`. In particular a map into a
closed subspace is smooth as soon as it is smooth into the ambient space. -/
theorem contDiffOn_of_linearIsometry_comp {X S E : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) {G : X → S} {U : Set X}
    (hU : IsOpen U) (h : ContDiffOn ℝ ∞ (ι ∘ G) U) : ContDiffOn ℝ ∞ G U := by
  sorry

end FiniteEnergyPlane
