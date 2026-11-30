-- Prove2me | Theorems.hex_d6.hex_69.Thm_Octonion_complexSubspace_smul
-- name    : Octonion.complexSubspace_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:24:02.225816+00:00
-- url     : https://prove2.me/theorems/d669c03d-ee96-43ae-b637-74a49e20d984
-- title:
--   Octonion: complex Subspace smul
-- statement:
--   The Octonion construction uses the complex Subspace smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L271-L275
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L271-L275

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.complexSubspace_smul (J : ComplexStructure) (r : ℝ) (a : Octonion)
    (ha : a ∈ complexSubspace J) :
    r • a ∈ complexSubspace J := by sorry
