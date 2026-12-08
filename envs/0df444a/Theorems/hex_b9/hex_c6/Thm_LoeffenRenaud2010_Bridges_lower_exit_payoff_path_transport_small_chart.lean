-- Prove2me | Theorems.hex_b9.hex_c6.Thm_LoeffenRenaud2010_Bridges_lower_exit_payoff_path_transport_small_chart
-- name    : LoeffenRenaud2010.Bridges.lower_exit_payoff_path_transport_small_chart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:20:47.093228+00:00
-- url     : https://prove2.me/theorems/b9c6456f-b4bc-5638-a76c-d350bae09659
-- title:
--   The stopped lower-exit payoff pulls back from a small path chart
-- statement:
--   The stopped reward depends only on the coordinates and therefore transports along the chart even when the original sample space is in a larger universe.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.lower_exit_payoff_path_transport_small_chart {Ω : Type*} {Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (κ : Ω → Z) (hκ : Measurable κ)
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Z → ℝ)
    (hpath : ∀ t w, Y t (κ w) = X t w)
    (q θ x : ℝ)
    (hpay : Measurable (Kyprianou.Ch08.StageB.downEsscherPayoff Y q θ x)) :
    (∫ p, Kyprianou.Ch08.StageB.downEsscherPayoff Y q θ x p ∂(P.map κ)) =
      ∫ w, Kyprianou.Ch08.StageB.downEsscherPayoff X q θ x w ∂P := by
  sorry
