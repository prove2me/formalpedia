-- Prove2me | Theorems.hex_bd.hex_59.Thm_FD1D_BellmanCertificate_chartPlus_nonnegative
-- name    : FD1D.BellmanCertificate.chartPlus_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:50.837617+00:00
-- url     : https://prove2.me/theorems/bd59ce3c-a11b-5c9c-997d-249f8832b4ea
-- title:
--   Bellman Certificate: chart Plus nonnegative
-- statement:
--   The Bellman Certificate construction uses the chart Plus nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L596-L604
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L596-L604

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.chartPlus_nonnegative
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ projectiveBellmanRealAt (2 * (1 + u)) (2 * v + z) u v := by sorry
