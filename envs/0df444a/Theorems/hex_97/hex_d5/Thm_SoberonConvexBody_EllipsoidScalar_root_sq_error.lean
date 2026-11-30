-- Prove2me | Theorems.hex_97.hex_d5.Thm_SoberonConvexBody_EllipsoidScalar_root_sq_error
-- name    : SoberonConvexBody.EllipsoidScalar.root_sq_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:31.494318+00:00
-- url     : https://prove2.me/theorems/97d5b313-16be-472e-b698-a86e4d717f52
-- title:
--   Ellipsoid Scalar: root sq error
-- statement:
--   The Ellipsoid Scalar construction uses the root sq error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L93-L129
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/EllipsoidScalar.lean#L93-L129

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar

theorem SoberonConvexBody.EllipsoidScalar.root_sq_error (a b c d : Real) (hd : 0 ≤ d) (hsmall : d ≤ 1/100)
    (ha : |a-1| ≤ d) (hb : |b| ≤ d) (hc0 : 0 ≤ c) (hc : c ≤ d^2) :
    |positiveRoot a b c ^ 2 - 1| ≤ 9*d ∧
      |positiveRoot a b c - 1| ≤ 9*d := by sorry
