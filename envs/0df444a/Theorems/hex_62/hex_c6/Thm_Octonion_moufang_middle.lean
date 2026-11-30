-- Prove2me | Theorems.hex_62.hex_c6.Thm_Octonion_moufang_middle
-- name    : Octonion.moufang_middle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:14:55.168169+00:00
-- url     : https://prove2.me/theorems/62c64c9a-2d63-4abc-a534-2efac3d22c11
-- title:
--   Octonion: moufang middle
-- statement:
--   The Octonion construction uses the moufang middle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L227-L229
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L227-L229

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 6400000

theorem Octonion.moufang_middle (a b c : Octonion) :
    mul (mul a b) (mul c a) = mul a (mul (mul b c) a) := by sorry
