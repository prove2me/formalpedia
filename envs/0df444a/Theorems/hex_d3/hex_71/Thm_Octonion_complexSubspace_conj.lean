-- Prove2me | Theorems.hex_d3.hex_71.Thm_Octonion_complexSubspace_conj
-- name    : Octonion.complexSubspace_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:23:56.13998+00:00
-- url     : https://prove2.me/theorems/d371d3de-ba22-5251-8eff-fe41ba5c1829
-- title:
--   Octonion: complex Subspace conj
-- statement:
--   The Octonion construction uses the complex Subspace conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L277-L284
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L277-L284

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.complexSubspace_conj (J : ComplexStructure) (a : Octonion)
    (ha : a ∈ complexSubspace J) :
    conj a ∈ complexSubspace J := by sorry
