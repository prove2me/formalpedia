-- Prove2me | Theorems.hex_c8.hex_29.Thm_FD1D_BellmanCertificate_chartTwo_nonnegative
-- name    : FD1D.BellmanCertificate.chartTwo_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:56.959945+00:00
-- url     : https://prove2.me/theorems/c82933f4-10bc-5b91-834c-3f33497c6834
-- title:
--   Bellman Certificate: chart Two nonnegative
-- statement:
--   The Bellman Certificate construction uses the chart Two nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L616-L624
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L616-L624

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.chartTwo_nonnegative
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ bellmanRealAt (2 * u + 2 * v + z) (-2 * u - v) (u + v) := by sorry
