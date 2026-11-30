-- Prove2me | Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
-- name    : Octonion.neg_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:16:42.167589+00:00
-- url     : https://prove2.me/theorems/816e4d83-17ba-5133-ad35-55e03caf18f4
-- title:
--   Octonion: neg coords
-- statement:
--   The Octonion construction uses the neg coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L77-L77
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L77-L77

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.neg_coords (a : Octonion) (i : Fin 8) : (-a).coords i = -(a.coords i) := by sorry

attribute [defeq] Octonion.neg_coords
