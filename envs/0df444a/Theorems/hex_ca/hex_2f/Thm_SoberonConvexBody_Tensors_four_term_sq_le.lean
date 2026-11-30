-- Prove2me | Theorems.hex_ca.hex_2f.Thm_SoberonConvexBody_Tensors_four_term_sq_le
-- name    : SoberonConvexBody.Tensors.four_term_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:27.636433+00:00
-- url     : https://prove2.me/theorems/ca2fac37-225e-576c-9bff-4b750cb4a495
-- title:
--   Tensors: four term sq le
-- statement:
--   Four-term Cauchy inequality, supplied with an explicit square certificate.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L80-L83
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L80-L83

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.four_term_sq_le (a b c d : Real) :
    (a + b + c + d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by sorry
