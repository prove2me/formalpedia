-- Prove2me | Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
-- name    : FD1D.BellmanCertificate.DPoly.eval_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:49:17.836842+00:00
-- url     : https://prove2.me/theorems/7238ef2e-786c-4b1b-93ee-ce70086047c0
-- title:
--   DPoly: eval const
-- statement:
--   The DPoly construction uses the eval const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L147-L150
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L147-L150

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.eval_const [CommRing S]
    (f : R → S) (x : S) (a : R) :
    eval f x (const a) = f a := by sorry
