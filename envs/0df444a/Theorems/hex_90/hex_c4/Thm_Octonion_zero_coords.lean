-- Prove2me | Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
-- name    : Octonion.zero_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:15:59.459062+00:00
-- url     : https://prove2.me/theorems/90c41b4b-862f-485a-9f5d-4a547292ff44
-- title:
--   Octonion: zero coords
-- statement:
--   The Octonion construction uses the zero coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L74-L74
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L74-L74

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.zero_coords (i : Fin 8) : (0 : Octonion).coords i = 0 := by sorry

attribute [defeq] Octonion.zero_coords
