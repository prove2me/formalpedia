-- Prove2me | Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one
-- name    : SoberonConvexBody.Tensors.IsONFrame.norm_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:26.782505+00:00
-- url     : https://prove2.me/theorems/6d9a5174-ad9b-5883-9d8f-2c29f9c60a32
-- title:
--   Is ONFrame: norm eq one
-- statement:
--   Every vector in an orthonormal frame has norm one.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L95-L99
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L95-L99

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

theorem SoberonConvexBody.Tensors.IsONFrame.norm_eq_one {q : Fin 4 → E4} (hq : IsONFrame q) (i : Fin 4) :
    ‖q i‖ = 1 := by sorry
