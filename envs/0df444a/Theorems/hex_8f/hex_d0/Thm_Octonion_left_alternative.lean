-- Prove2me | Theorems.hex_8f.hex_d0.Thm_Octonion_left_alternative
-- name    : Octonion.left_alternative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:05:46.900378+00:00
-- url     : https://prove2.me/theorems/8fd0a4ac-eaf0-4f7d-9bc7-b25c84216df6
-- title:
--   Octonion: left alternative
-- statement:
--   Octonions ARE alternative: a(ab) = (aa)b and (ba)a = b(aa).
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L150-L152
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L150-L152

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 1600000

theorem Octonion.left_alternative (a b : Octonion) :
    mul a (mul a b) = mul (mul a a) b := by sorry
