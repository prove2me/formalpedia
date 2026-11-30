-- Prove2me | Theorems.hex_5e.hex_11.Thm_P2M_Octonion_mul_one__9fa469e80662
-- name    : P2M_Octonion_mul_one__9fa469e80662
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:18:07.04001+00:00
-- url     : https://prove2.me/theorems/5e11d67e-6f2e-4973-a3c6-9f045753babf
-- title:
--   P2 M Octonion mul one  9fa469e80662: P2 M Octonion mul one  9fa469e80662
-- statement:
--   Octonionic multiplication has a two-sided identity.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L132-L133
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L132-L133

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem P2M_Octonion_mul_one__9fa469e80662 (a : Octonion) : mul a one = a := by sorry

alias «Octonion».«mul_one'» := P2M_Octonion_mul_one__9fa469e80662
