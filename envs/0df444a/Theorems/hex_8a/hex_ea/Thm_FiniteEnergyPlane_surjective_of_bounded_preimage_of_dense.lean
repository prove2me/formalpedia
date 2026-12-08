-- Prove2me | Theorems.hex_8a.hex_ea.Thm_FiniteEnergyPlane_surjective_of_bounded_preimage_of_dense
-- name    : FiniteEnergyPlane.surjective_of_bounded_preimage_of_dense
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T17:58:23.172744+00:00
-- url     : https://prove2.me/theorems/8aea6a7c-a804-5a5f-b9f1-2e47979128f1
-- title:
--   Bounded preimages on a dense subspace give surjectivity
-- statement:
--   Let $E$ be a real Banach space, $X\subseteq E$ a closed subspace, $F$ a real normed space, $Y\subseteq F$ a subspace and $T:X\to Y$ a continuous linear map. Let $D\subseteq F$ be a subspace with $D\subseteq Y\subseteq\overline D$, and suppose there is a constant $C$ such that every $y\in D$ equals $Tx$ for some $x\in X$ with $\|x\|\le C\|y\|$. Then $T$ is surjective onto $Y$.
--
--   Role: abstract step that turns solvability with bounds for smooth right-hand sides into surjectivity of an operator between Sobolev-type completions (Hofer's local disk family, Thm 17); reusable for any operator between closures of smooth data.
-- source:
--   Standard functional analysis; cf. H. Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Springer 2011, Chapter 6

import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- A continuous linear map from a closed subspace of a Banach space onto a subspace `Y` is
surjective when every vector of a subspace `D` with `D ≤ Y ⊆ closure D` has a preimage of norm at
most `C` times its norm. -/
theorem surjective_of_bounded_preimage_of_dense {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Submodule ℝ E) (hX : IsClosed (X : Set E)) (Y : Submodule ℝ F) (T : X →L[ℝ] Y)
    (D : Submodule ℝ F) (hDY : D ≤ Y) (hYD : (Y : Set F) ⊆ closure (D : Set F)) (C : ℝ)
    (hC : ∀ y ∈ D, ∃ x : E, ∃ hx : x ∈ X, (T ⟨x, hx⟩ : F) = y ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective T := by
  sorry

end FiniteEnergyPlane
