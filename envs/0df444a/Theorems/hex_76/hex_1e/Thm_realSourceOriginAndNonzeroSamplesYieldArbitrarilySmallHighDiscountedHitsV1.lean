-- Prove2me | Theorems.hex_76.hex_1e.Thm_realSourceOriginAndNonzeroSamplesYieldArbitrarilySmallHighDiscountedHitsV1
-- name    : realSourceOriginAndNonzeroSamplesYieldArbitrarilySmallHighDiscountedHitsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:46:22.936584+00:00
-- url     : https://prove2.me/theorems/761e3310-a1e9-5290-af46-44987dede57d
-- title:
--   Returns at the origin force high discounted hitting values at arbitrarily small nonzero levels
-- statement:
--   For a real Lévy process with deterministic positive times decreasing to zero along which its marginals have no origin atom, positive discounted return to zero implies arbitrarily small nonzero levels have at least three quarters of the origin discounted hit probability. Here the discount is at unit rate and uses strictly positive contact times. The proof is deterministic restart, right continuity and Fatou.
-- source:
--   Bretagnolle (1971), Theorems 1–3; supporting lemma for Kyprianou Chapter 7, Theorem 7.12.

import Theorems.hex_61.hex_55.Thm_expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
import Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
import Mathlib
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem realSourceOriginAndNonzeroSamplesYieldArbitrarilySmallHighDiscountedHitsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (s : ℕ → NNReal) (hs : ∀ n, 0 < s n) (hsL : Tendsto s atTop (𝓝 0))
    (hs0 : ∀ n, ∀ᵐ w ∂P, X (s n) w ≠ 0)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : NNReal),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t:NNReal):ℝ))) else 0 ∂P)
    (h0 : 0 < (H 0).toReal) :
    ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, x ≠ 0 ∧ |x| < ε ∧ 3*(H 0).toReal/4 ≤ (H x).toReal := by sorry
