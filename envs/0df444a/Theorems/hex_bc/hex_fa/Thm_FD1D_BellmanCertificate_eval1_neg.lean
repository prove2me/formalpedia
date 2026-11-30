-- Prove2me | Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
-- name    : FD1D.BellmanCertificate.eval1_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:55:18.798473+00:00
-- url     : https://prove2.me/theorems/bcfabc7f-89ab-4af5-aacc-25ced353abdf
-- title:
--   Bellman Certificate: eval1 neg
-- statement:
--   The Bellman Certificate construction uses the eval1 neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L213-L216
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L213-L216

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval1_neg (p : DPoly ℤ) (z : ℝ) :
    eval1 (-p) z = -eval1 p z := by sorry
