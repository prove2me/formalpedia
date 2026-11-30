-- Prove2me | Theorems.hex_5e.hex_40.Thm_Octonion_moufang_right
-- name    : Octonion.moufang_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:33:27.791055+00:00
-- url     : https://prove2.me/theorems/5e4053b5-9a48-49fb-ae12-ced5c3c7a400
-- title:
--   Octonion: moufang right
-- statement:
--   Right Moufang identity: ((ca)b)a = c(a(ba)).
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L221-L223
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L221-L223

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 3200000

theorem Octonion.moufang_right (a b c : Octonion) :
    mul (mul (mul c a) b) a = mul c (mul a (mul b a)) := by sorry
