-- Prove2me | Theorems.hex_87.hex_c7.Thm_Kyprianou_Ch05_aeExistsOfMeasureRealLowerBoundOneV1
-- name    : Kyprianou.Ch05.aeExistsOfMeasureRealLowerBoundOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:41:21.914872+00:00
-- url     : https://prove2.me/theorems/87c778ed-cb7a-49bb-afa4-18b3b28adb57
-- title:
--   aeExistsOfMeasureRealLowerBoundOneV1
-- statement:
--   A countable union of measurable events has probability one when individual event probabilities admit lower bounds tending to one.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), finite activity

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.aeExistsOfMeasureRealLowerBoundOneV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (A : ℕ → Set Omega)
    (hA : ∀ n, MeasurableSet (A n)) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (nhds 1))
    (hb : ∀ n, c n ≤ (P (A n)).toReal) :
    ∀ᵐ w ∂P, ∃ n, w ∈ A n := by sorry
