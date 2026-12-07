-- Prove2me | Theorems.hex_65.hex_8b.Thm_Kyprianou_Ch10_Bridges_deterministic_future_path_product_law
-- name    : Kyprianou.Ch10.Bridges.deterministic_future_path_product_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:20:05.894715+00:00
-- url     : https://prove2.me/theorems/658b0d5f-a83c-57c6-ad13-9c6b40aa53a2
-- title:
--   The genuine future increment path is independent of a deterministic history observable
-- statement:
--   Evaluate the accepted strong Markov event-indicator identity at a constant time. Testing pullbacks of rectangles gives independence for arbitrary measurable history observables.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem Kyprianou.Ch10.Bridges.deterministic_future_path_product_law {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (L : SpectrallyNegativeLevy P F)
    (s : ℝ≥0) (H : Ω → E) (hH : Measurable[F s] H) :
    Measure.map (fun w => (H w,fun u : ℝ≥0 => L.X (s+u) w - L.X s w)) P =
      (Measure.map H P).prod (Measure.map (fun w u => L.X u w) P) := by sorry
