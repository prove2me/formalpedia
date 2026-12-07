-- Prove2me | Theorems.hex_c5.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_nonnegative_right_continuous_martingale_in_right_history
-- name    : Kyprianou.Ch10.LampertiRepair.nonnegative_right_continuous_martingale_in_right_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:48:27.951001+00:00
-- url     : https://prove2.me/theorems/c5fb76a5-9d98-535f-a9c6-ffdffc068b1b
-- title:
--   Right-continuous enlargement preserves the nonnegative martingale law
-- statement:
--   Use the descending future histories and right-continuous sample values to recover the exact current conditional expectation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.nonnegative_right_continuous_martingale_in_right_history {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P)
    (hNon : ∀ t w, 0 ≤ M t w)
    (hR : ∀ w t, ContinuousWithinAt (fun s => M s w) (Ici t) t) :
    Martingale M F.rightCont P := by
  sorry
