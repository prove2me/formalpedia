-- Prove2me | Theorems.hex_a9.hex_34.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_neg
-- name    : FD1D.BellmanCertificate.DPoly.evalCoeffs_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:56:52.60378+00:00
-- url     : https://prove2.me/theorems/a934974f-3591-4f1f-893d-72a359b054a0
-- title:
--   DPoly: eval Coeffs neg
-- statement:
--   The DPoly construction uses the eval Coeffs neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L106-L114
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L106-L114

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.evalCoeffs_neg [Neg R] [CommRing S]
    (f : R → S) (hfneg : ∀ a, f (-a) = -f a)
    (x : S) (p : List R) :
    evalCoeffs f x (p.map (-·)) = -evalCoeffs f x p := by sorry
