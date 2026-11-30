-- Prove2me | Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
-- name    : FD1D.BellmanCertificate.eval2_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:56:54.624249+00:00
-- url     : https://prove2.me/theorems/83f8513a-6054-5ba6-b1e7-0dc6791b1449
-- title:
--   Bellman Certificate: eval2 mul
-- statement:
--   The Bellman Certificate construction uses the eval2 mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L251-L258
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L251-L258

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval2_mul (p q : DPoly (DPoly ℤ)) (v z : ℝ) :
    eval2 (p * q) v z = eval2 p v z * eval2 q v z := by sorry
