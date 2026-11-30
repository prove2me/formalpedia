-- Prove2me | Theorems.hex_d4.hex_37.Thm_SoberonConvexBody_Tensors_A0_diag
-- name    : SoberonConvexBody.Tensors.A0_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:21.011545+00:00
-- url     : https://prove2.me/theorems/d4376b9a-91b1-55bc-8523-57c6f5dc08fd
-- title:
--   Tensors: A0 diag
-- statement:
--   Diagonal polynomial associated to `A0`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L57-L60
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L57-L60

import Mathlib
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Tensors
open scoped BigOperators
local notation "x₀(" x ")" => x (0 : Fin 4)
local notation "x₁(" x ")" => x (1 : Fin 4)
local notation "x₂(" x ")" => x (2 : Fin 4)
local notation "x₃(" x ")" => x (3 : Fin 4)

theorem SoberonConvexBody.Tensors.A0_diag (x : E4) :
    A0 x x x = x₀(x) * mForm x x := by sorry
