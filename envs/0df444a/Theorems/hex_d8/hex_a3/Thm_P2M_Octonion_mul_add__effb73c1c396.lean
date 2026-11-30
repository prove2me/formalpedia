-- Prove2me | Theorems.hex_d8.hex_a3.Thm_P2M_Octonion_mul_add__effb73c1c396
-- name    : P2M_Octonion_mul_add__effb73c1c396
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:13.717415+00:00
-- url     : https://prove2.me/theorems/d8a3d968-6f2a-5bbd-93d1-0c4500c61b56
-- title:
--   P2 M Octonion mul add  effb73c1c396: P2 M Octonion mul add  effb73c1c396
-- statement:
--   The P2 M Octonion mul add  effb73c1c396 construction uses the P2 M Octonion mul add  effb73c1c396 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L240-L241
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L240-L241

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 800000

theorem P2M_Octonion_mul_add__effb73c1c396 (a b c : Octonion) : mul a (b + c) = mul a b + mul a c := by sorry

alias «Octonion».«mul_add'» := P2M_Octonion_mul_add__effb73c1c396
