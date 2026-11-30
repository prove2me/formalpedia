-- Prove2me | Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
-- name    : FD1D.BellmanCertificate.eval1_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:55:34.786424+00:00
-- url     : https://prove2.me/theorems/ab436cf1-da4c-479a-9fbd-c7a29feca019
-- title:
--   Bellman Certificate: eval1 mul
-- statement:
--   The Bellman Certificate construction uses the eval1 mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L218-L223
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L218-L223

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval1_mul (p q : DPoly ℤ) (z : ℝ) :
    eval1 (p * q) z = eval1 p z * eval1 q z := by sorry
