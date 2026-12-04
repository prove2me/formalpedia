-- Prove2me | Theorems.hex_d8.hex_48.Thm_unitResolventExactDiscountAndEntranceTestsForAnyShrinkingRadiiV1
-- name    : unitResolventExactDiscountAndEntranceTestsForAnyShrinkingRadiiV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:46:22.138297+00:00
-- url     : https://prove2.me/theorems/d84867d2-4630-591d-8f53-3198c90ce042
-- title:
--   Exact point discounts and unit resolvent entrance comparisons at arbitrary decreasing radii
-- statement:
--   On a complete real Lévy source with its completed natural filtration, the unit exponential observation law has two-sided interval entrance comparisons for any decreasing positive radii converging to zero. The lower comparison is pointwise for every center, and the upper comparison uses measurable discounted interval hits converging to the exact discounted positive point hit.
-- source:
--   Bretagnolle (1971), Theorems 1–3; supporting lemma for Kyprianou Chapter 7, Theorem 7.12.

import Theorems.hex_61.hex_55.Thm_expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
import Theorems.hex_79.hex_d5.Thm_levyPositiveClosedIntervalHittingTimesIncreaseToExactNonzeroPointV1
import Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
import Theorems.hex_09.hex_2e.Thm_strongMarkovJointFiniteTimeAndFuturePathLawV1
import Theorems.hex_ad.hex_04.Thm_translatedClosedHittingTimeHasJointMeasurableVersionV1
import Theorems.hex_67.hex_81.Thm_unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1
import Mathlib
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem unitResolventExactDiscountAndEntranceTestsForAnyShrinkingRadiiV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (r : ℕ → ℝ) (hr₀ : ∀ n, 0 < r n) (hrA : Antitone r) (hrL : Tendsto r atTop (𝓝 0))
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1) :
    ∃ (h : ℝ → ℝ≥0∞) (G : ℕ → ℝ → ℝ≥0∞), Measurable h ∧
      (∀ x, h x = ∫⁻ w, ⨆ t : Ioi (0:NNReal),
        if X t w = x then ENNReal.ofReal (Real.exp (-((t:NNReal):ℝ))) else 0 ∂P) ∧
      (∀ x, h x ≤ 1) ∧
      (∀ x, (0 < h x) ↔ (0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})) ∧
      (∀ n, Measurable (G n)) ∧ (∀ n x, G n x ≤ 1) ∧
      (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (h x))) ∧
      (∀ r : ℝ, 0 < r → ∀ x : ℝ,
        h x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r))) ∧
      (∀ n, ∀ᵐ x ∂volume,
        M (Icc (x-r n) (x+r n)) ≤ G n x * M (Icc (-(2*r n)) (2*r n))) := by sorry
