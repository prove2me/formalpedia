-- Prove2me | Theorems.hex_b3.hex_b2.Thm_SoberonConvexBody_EllipsoidScalar_root_bounds
-- name    : SoberonConvexBody.EllipsoidScalar.root_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:20.310082+00:00
-- url     : https://prove2.me/theorems/b3b24955-e439-5864-b98a-b4f103a53171
-- title:
--   Ellipsoid Scalar: root bounds
-- statement:
--   The Ellipsoid Scalar construction uses the root bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L75-L91
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L75-L91

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar

theorem SoberonConvexBody.EllipsoidScalar.root_bounds (a b c d : Real) (hd : 0 ≤ d) (hsmall : d ≤ 1/100)
    (ha : |a-1| ≤ d) (hb : |b| ≤ d) (hc0 : 0 ≤ c) (hc : c ≤ d^2) :
    1/2 ≤ positiveRoot a b c ∧ positiveRoot a b c ≤ 2 := by sorry
