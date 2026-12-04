-- Prove2me | Theorems.hex_89.hex_c9.Thm_exercise73AllTimeSupremumObservableV1
-- name    : exercise73AllTimeSupremumObservableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:15:56.51053+00:00
-- url     : https://prove2.me/theorems/89c9707d-e1bc-5404-a771-ba912958d2f5
-- title:
--   Measurable extended all-time supremum and strict passage
-- statement:
--   For the exact Chapter 7 process, the extended supremum is almost surely measurable, its finite event is exactly upper boundedness, and its strict survival events equal eventual passage above every nonnegative level.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.3

import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem exercise73AllTimeSupremumObservableV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ V : Omega → ENNReal, AEMeasurable V P ∧
      (∀ᵐ w ∂P, (∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w)) ∧
        (V w ≠ ⊤ ↔ BddAbove (range (fun t : NNReal => X t w))) ∧
        (V w ≠ ⊤ → (V w).toReal = sSup (range (fun t : NNReal => X t w)))) := by sorry
