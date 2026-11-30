-- Prove2me | Theorems.hex_8e.hex_fa.Thm_Octonion_moufang_left
-- name    : Octonion.moufang_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:14:25.494133+00:00
-- url     : https://prove2.me/theorems/8efa56f1-e9e8-5cca-b6b0-1d66bfdc30fe
-- title:
--   Octonion: moufang left
-- statement:
--   The Moufang identities (characterize alternative algebras).
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L214-L216
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L214-L216

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 3200000

theorem Octonion.moufang_left (a b c : Octonion) :
    mul a (mul b (mul a c)) = mul (mul (mul a b) a) c := by sorry
