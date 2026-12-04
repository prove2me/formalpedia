-- Prove2me | Theorems.hex_95.hex_37.Thm_Kyprianou_Ch07_levyLateVisitSmallBallTailBoundsV2
-- name    : Kyprianou.Ch07.levyLateVisitSmallBallTailBoundsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:58:35.284228+00:00
-- url     : https://prove2.me/theorems/95373bf1-0524-56ba-b721-042fcacaa1d4
-- title:
--   Kyprianou.Ch07.levyLateVisitSmallBallTailBoundsV2
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.levyLateVisitSmallBallTailBoundsV2 from oversized parent candidate 5c88b715295cdf7c46b39177e8aa75012190c47b28aa7f59747a2f9eff9255aa.
-- source:
--   candidate-decomposition:37f98a5a-851c-56d4-95e7-b074baa6a1be:5c88b715295cdf7c46b39177e8aa75012190c47b28aa7f59747a2f9eff9255aa

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
open Kyprianou.Ch07

theorem Kyprianou.Ch07.levyLateVisitSmallBallTailBoundsV2
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ (p : ℕ → ENNReal) (δ : ℕ → NNReal),
      (⨆ j, p j) = 1 ∧ (∀ j, 0 < δ j) ∧
      ∀ j k : ℕ,
        p j * P {w | ∃ t : NNReal, (k : NNReal) ≤ t ∧ |X t w| < a} ≤
          P {w | (δ j : ENNReal) ≤
            ∫⁻ t : ℝ in Ici (k : ℝ), if |X t.toNNReal w| < b then 1 else 0} := by sorry
