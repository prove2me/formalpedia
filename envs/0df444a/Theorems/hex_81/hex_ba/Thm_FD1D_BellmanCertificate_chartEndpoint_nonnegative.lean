-- Prove2me | Theorems.hex_81.hex_ba.Thm_FD1D_BellmanCertificate_chartEndpoint_nonnegative
-- name    : FD1D.BellmanCertificate.chartEndpoint_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:19.894663+00:00
-- url     : https://prove2.me/theorems/81badae6-d512-4f98-aa78-b87cb25e8050
-- title:
--   Bellman Certificate: chart Endpoint nonnegative
-- statement:
--   The Bellman Certificate construction uses the chart Endpoint nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L636-L644
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L636-L644

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.chartEndpoint_nonnegative
    {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ projectiveBellmanRealAt 2 (2 * v + z) 1 v := by sorry
