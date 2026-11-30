-- Prove2me | Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
-- name    : FD1D.BellmanCertificate.eval2_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:01:20.991158+00:00
-- url     : https://prove2.me/theorems/8e3298f5-1b7f-5928-a974-83a1ef192aa9
-- title:
--   Bellman Certificate: eval2 neg
-- statement:
--   The Bellman Certificate construction uses the eval2 neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L245-L249
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L245-L249

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval2_neg (p : DPoly (DPoly ℤ)) (v z : ℝ) :
    eval2 (-p) v z = -eval2 p v z := by sorry
