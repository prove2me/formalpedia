-- Prove2me | Theorems.hex_96.hex_22.Thm_SoberonConvexBody_EllipsoidScalar_quadratic_le_iff
-- name    : SoberonConvexBody.EllipsoidScalar.quadratic_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:20.241207+00:00
-- url     : https://prove2.me/theorems/9622581a-2e10-563f-99cf-501151874624
-- title:
--   Ellipsoid Scalar: quadratic le iff
-- statement:
--   The Ellipsoid Scalar construction uses the quadratic le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L48-L73
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L48-L73

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar

theorem SoberonConvexBody.EllipsoidScalar.quadratic_le_iff (a b c r : Real) (ha : 0 < a) (hc : c < 1)
    (hr : 0 ≤ r) :
    a*r^2+2*b*r+c ≤ 1 ↔ r ≤ positiveRoot a b c := by sorry
