-- Prove2me | Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
-- name    : FD1D.BellmanCertificate.eval2_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:01:44.297068+00:00
-- url     : https://prove2.me/theorems/83ef5640-773e-4f12-a75c-e8a866dbaffc
-- title:
--   Bellman Certificate: eval2 pow
-- statement:
--   The Bellman Certificate construction uses the eval2 pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L260-L268
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L260-L268

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval2_pow (p : DPoly (DPoly ℤ)) (v z : ℝ) (n : ℕ) :
    eval2 (p ^ n) v z = eval2 p v z ^ n := by sorry
