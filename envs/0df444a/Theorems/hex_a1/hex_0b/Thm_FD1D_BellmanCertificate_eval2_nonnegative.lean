-- Prove2me | Theorems.hex_a1.hex_0b.Thm_FD1D_BellmanCertificate_eval2_nonnegative
-- name    : FD1D.BellmanCertificate.eval2_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:56.063143+00:00
-- url     : https://prove2.me/theorems/a10bd010-0139-42a2-8b7b-417c8b0f1100
-- title:
--   Bellman Certificate: eval2 nonnegative
-- statement:
--   The Bellman Certificate construction uses the eval2 nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L548-L555
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L548-L555

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval2_nonnegative
    {p : DPoly (DPoly ℤ)} (hp : allNonnegative2 p = true)
    {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ eval2 p v z := by sorry
