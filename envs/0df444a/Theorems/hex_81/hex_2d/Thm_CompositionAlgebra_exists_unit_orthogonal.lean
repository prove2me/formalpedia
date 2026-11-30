-- Prove2me | Theorems.hex_81.hex_2d.Thm_CompositionAlgebra_exists_unit_orthogonal
-- name    : CompositionAlgebra.exists_unit_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:59.545258+00:00
-- url     : https://prove2.me/theorems/812da62a-50d6-5cb2-be16-715e083bdcd4
-- title:
--   Composition Algebra: exists unit orthogonal
-- statement:
--   **Every proper subspace of a Euclidean composition algebra has a unit normal.** This is the
--   only place finite-dimensionality is used, and it is where the doubling gets its input.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L117-L138
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L117-L138

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
omit [Nontrivial C]

theorem CompositionAlgebra.exists_unit_orthogonal {A : Submodule ℝ C} (hA : A ≠ ⊤) :
    ∃ u : C, (∀ a ∈ A, ip u a = 0) ∧ nf u = 1 := by sorry
