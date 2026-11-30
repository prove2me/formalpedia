-- Prove2me | Theorems.hex_50.hex_e6.Thm_Octonion_mul_eq_zero_iff
-- name    : Octonion.mul_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:06:29.573821+00:00
-- url     : https://prove2.me/theorems/50e685d6-9e36-4b47-867a-167e425dd108
-- title:
--   Octonion: mul eq zero iff
-- statement:
--   Octonions form a division algebra: ab = 0 implies a = 0 or b = 0.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L170-L190
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L170-L190

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.mul_eq_zero_iff (a b : Octonion) :
    mul a b = 0 ↔ a = 0 ∨ b = 0 := by sorry
