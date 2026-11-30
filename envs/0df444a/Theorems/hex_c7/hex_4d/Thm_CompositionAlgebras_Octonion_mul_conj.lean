-- Prove2me | Theorems.hex_c7.hex_4d.Thm_CompositionAlgebras_Octonion_mul_conj
-- name    : CompositionAlgebras.Octonion.mul_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:09.906691+00:00
-- url     : https://prove2.me/theorems/c74d9996-fc09-4381-b5ed-8d5f0e053a89
-- title:
--   Octonion: mul conj
-- statement:
--   a * a* = N(a) * 1.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L206-L209
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L206-L209

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 400000

theorem CompositionAlgebras.Octonion.mul_conj (a : Octonion) :
    mul a (conj a) = norm_sq a • one := by sorry

alias «Octonion».«mul_conj» := CompositionAlgebras.Octonion.mul_conj
