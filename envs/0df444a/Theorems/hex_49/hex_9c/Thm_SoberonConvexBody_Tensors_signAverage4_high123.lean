-- Prove2me | Theorems.hex_49.hex_9c.Thm_SoberonConvexBody_Tensors_signAverage4_high123
-- name    : SoberonConvexBody.Tensors.signAverage4_high123
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:09.386868+00:00
-- url     : https://prove2.me/theorems/499c302b-95da-42b1-a7ea-f074beb6a2a4
-- title:
--   Tensors: sign Average4 high123
-- statement:
--   Parity extraction for the coordinate set 123.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorParity.lean#L30-L42
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorParity.lean#L30-L42

import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Tensors.signAverage4_high123 (tau : Real) (q : Fin 4 -> E4)
    (a b c d : Real) :
    signAverage4 (fun s0 s1 s2 s3 =>
      (s1 * s2 * s3) * tensorPolynomial tau
        (linearCombination4 q (s0 * a) (s1 * b) (s2 * c) (s3 * d))) =
      6 * (b * c * d) * A tau (q 1) (q 2) (q 3) := by sorry
