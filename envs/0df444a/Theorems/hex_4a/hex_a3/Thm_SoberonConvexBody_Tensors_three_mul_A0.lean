-- Prove2me | Theorems.hex_4a.hex_a3.Thm_SoberonConvexBody_Tensors_three_mul_A0
-- name    : SoberonConvexBody.Tensors.three_mul_A0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:02.052523+00:00
-- url     : https://prove2.me/theorems/4aa3377c-58b0-551e-bcf9-d3c3b6963207
-- title:
--   Tensors: three mul A0
-- statement:
--   The formula used throughout Soberon's proof.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L75-L79
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L75-L79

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

theorem SoberonConvexBody.Tensors.three_mul_A0 (x y z : E4) :
    3 * A0 x y z =
      x₀(x) * mForm y z + x₀(y) * mForm x z + x₀(z) * mForm x y := by sorry
