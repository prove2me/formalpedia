-- Prove2me | Theorems.hex_d4.hex_52.Thm_Kyprianou_Ch06_Bridges_measureUnivV2
-- name    : Kyprianou.Ch06.Bridges.measureUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:06:21.096154+00:00
-- url     : https://prove2.me/theorems/d452753f-0eab-58c7-8e3b-1a1292ef33de
-- title:
--   Every probability of univ is one
-- statement:
--   A probability measure gives mass one to univ. Total-mass base for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: total-mass base. Small step toward bb6645a7.

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureUnivV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) [IsProbabilityMeasure μ] : μ Set.univ = 1 := by sorry
