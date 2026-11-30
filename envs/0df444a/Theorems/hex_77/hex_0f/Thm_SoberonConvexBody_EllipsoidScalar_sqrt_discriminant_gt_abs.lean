-- Prove2me | Theorems.hex_77.hex_0f.Thm_SoberonConvexBody_EllipsoidScalar_sqrt_discriminant_gt_abs
-- name    : SoberonConvexBody.EllipsoidScalar.sqrt_discriminant_gt_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:17.148449+00:00
-- url     : https://prove2.me/theorems/770f078b-1de4-56f9-96ae-2970de62ae49
-- title:
--   Ellipsoid Scalar: sqrt discriminant gt abs
-- statement:
--   The Ellipsoid Scalar construction uses the sqrt discriminant gt abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L15-L22
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L15-L22

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar

theorem SoberonConvexBody.EllipsoidScalar.sqrt_discriminant_gt_abs (a b c : Real) (ha : 0 < a) (hc : c < 1) :
    |b| < Real.sqrt (b^2+a*(1-c)) := by sorry
