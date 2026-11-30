-- Prove2me | Theorems.hex_b1.hex_d6.Thm_SoberonConvexBody_Tensors_B_diag
-- name    : SoberonConvexBody.Tensors.B_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:17.219667+00:00
-- url     : https://prove2.me/theorems/b1d6ec66-fd41-5761-809f-2e4043b539ab
-- title:
--   Tensors: B diag
-- statement:
--   Diagonal polynomial associated to `B`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L69-L72
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L69-L72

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

theorem SoberonConvexBody.Tensors.B_diag (x : E4) :
    B x x x x = (nForm x x)^2 := by sorry
