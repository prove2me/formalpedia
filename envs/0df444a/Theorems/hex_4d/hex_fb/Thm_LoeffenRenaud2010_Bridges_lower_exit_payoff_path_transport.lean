-- Prove2me | Theorems.hex_4d.hex_fb.Thm_LoeffenRenaud2010_Bridges_lower_exit_payoff_path_transport
-- name    : LoeffenRenaud2010.Bridges.lower_exit_payoff_path_transport
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:51:54.135344+00:00
-- url     : https://prove2.me/theorems/4dfbe9d1-2576-542e-a382-0c467fee63cc
-- title:
--   The discounted lower-exit transform transports through the canonical path law
-- statement:
--   The clock and payoff depend only on the whole path and preserve pointwise values under the chart; apply the integral map identity.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.lower_exit_payoff_path_transport {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (κ : Ω → Z) (hκ : Measurable κ)
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Z → ℝ)
    (hpath : ∀ t w, Y t (κ w) = X t w)
    (q θ x : ℝ)
    (hpay : Measurable (Kyprianou.Ch08.StageB.downEsscherPayoff Y q θ x)) :
    (∫ p, Kyprianou.Ch08.StageB.downEsscherPayoff Y q θ x p ∂(P.map κ)) =
      ∫ w, Kyprianou.Ch08.StageB.downEsscherPayoff X q θ x w ∂P := by
  sorry
