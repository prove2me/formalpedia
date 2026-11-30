-- Prove2me | Theorems.hex_8e.hex_8d.Thm_SoberonConvexBody_Tensors_C_diag
-- name    : SoberonConvexBody.Tensors.C_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:16.049308+00:00
-- url     : https://prove2.me/theorems/8e8dee0b-f4bc-5ac0-9fc9-6c11801cb1fc
-- title:
--   Tensors: C diag
-- statement:
--   Diagonal polynomial associated to `C`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L63-L66
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L63-L66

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

theorem SoberonConvexBody.Tensors.C_diag (x : E4) :
    C x x x = 6 * x₁(x) * x₂(x) * x₃(x) := by sorry
