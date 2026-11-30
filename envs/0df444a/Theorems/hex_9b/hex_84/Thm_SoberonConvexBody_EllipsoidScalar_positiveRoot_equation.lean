-- Prove2me | Theorems.hex_9b.hex_84.Thm_SoberonConvexBody_EllipsoidScalar_positiveRoot_equation
-- name    : SoberonConvexBody.EllipsoidScalar.positiveRoot_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:14.855766+00:00
-- url     : https://prove2.me/theorems/9b84f0e5-382c-5196-94fe-5ebde9c0cc91
-- title:
--   Ellipsoid Scalar: positive Root equation
-- statement:
--   The Ellipsoid Scalar construction uses the positive Root equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L30-L46
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L30-L46

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar

theorem SoberonConvexBody.EllipsoidScalar.positiveRoot_equation (a b c : Real) (ha : 0 < a) (hc : c < 1) :
    a * positiveRoot a b c ^ 2 + 2*b*positiveRoot a b c+c=1 := by sorry
