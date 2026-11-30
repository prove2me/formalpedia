-- Prove2me | Theorems.hex_78.hex_b3.Thm_FD1D_BellmanCertificate_eval1_nonnegative
-- name    : FD1D.BellmanCertificate.eval1_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:28.795939+00:00
-- url     : https://prove2.me/theorems/78b3d8ee-b2d6-45fa-8874-59a5788af88c
-- title:
--   Bellman Certificate: eval1 nonnegative
-- statement:
--   The Bellman Certificate construction uses the eval1 nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L539-L546
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L539-L546

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval1_nonnegative
    {p : DPoly ℤ} (hp : allNonnegative1 p = true)
    {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ eval1 p z := by sorry
