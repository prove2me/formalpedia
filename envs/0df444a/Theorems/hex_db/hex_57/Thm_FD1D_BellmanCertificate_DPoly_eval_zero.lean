-- Prove2me | Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
-- name    : FD1D.BellmanCertificate.DPoly.eval_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:44:37.519902+00:00
-- url     : https://prove2.me/theorems/db57fea0-fc78-589b-ad17-1c73e8697101
-- title:
--   DPoly: eval zero
-- statement:
--   The DPoly construction uses the eval zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L143-L145
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L143-L145

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.eval_zero [Zero R] [CommRing S]
    (f : R → S) (x : S) :
    eval f x (0 : DPoly R) = 0 := by sorry

attribute [defeq] FD1D.BellmanCertificate.DPoly.eval_zero
