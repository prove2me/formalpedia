-- Prove2me | Theorems.hex_d6.hex_0e.Thm_Loeffen2008_Bridges_dividendGradientPaysWithdrawal
-- name    : Loeffen2008.Bridges.dividendGradientPaysWithdrawal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:48:21.301858+00:00
-- url     : https://prove2.me/theorems/d60e98e9-2c81-517e-bf22-e0e2d0b64d5e
-- title:
--   Gradient constraint bounds an immediate dividend
-- statement:
--   For a continuous candidate on the nonnegative half-line, a derivative at least one at every positive reserve ensures each permitted cash withdrawal decreases candidate value by at least the dividend.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.dividendGradientPaysWithdrawal (v : ℝ → ℝ) (hv : ContinuousOn v (Ici 0))
    (hD : DifferentiableOn ℝ v (Ioi 0)) (hder : ∀ t > 0, 1 ≤ deriv v t)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y-x ≤ v y-v x := by sorry
