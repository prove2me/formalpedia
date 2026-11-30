-- Prove2me | Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
-- name    : FD1D.BellmanCertificate.eval1_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:55:13.074833+00:00
-- url     : https://prove2.me/theorems/d3df48de-2d89-4f27-9f78-f3c5e06d0c76
-- title:
--   Bellman Certificate: eval1 add
-- statement:
--   The Bellman Certificate construction uses the eval1 add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L207-L211
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L207-L211

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval1_add (p q : DPoly ℤ) (z : ℝ) :
    eval1 (p + q) z = eval1 p z + eval1 q z := by sorry
