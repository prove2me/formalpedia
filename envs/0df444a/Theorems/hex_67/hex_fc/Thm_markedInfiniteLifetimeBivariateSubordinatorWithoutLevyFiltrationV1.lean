-- Prove2me | Theorems.hex_67.hex_fc.Thm_markedInfiniteLifetimeBivariateSubordinatorWithoutLevyFiltrationV1
-- name    : markedInfiniteLifetimeBivariateSubordinatorWithoutLevyFiltrationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:24:45.797148+00:00
-- url     : https://prove2.me/theorems/67fc6063-5479-5c85-8bc3-1a1224317545
-- title:
--   An arbitrary marked maximum clock without killing yields a genuine bivariate subordinator
-- statement:
--   For an actual admissible independently marked maximum clock with every inverse label finite almost surely, the pair of chronological inverse time and running-maximum height is a bivariate subordinator on the completed sample. The given local-time filtration need not itself carry the full chronological Lévy history.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.10; used in Chapter 7, Exercise 7.5

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_e8.hex_82.Thm_Kyprianou_Ch06_WorkerC_completeRegenerativeFiltration
import Theorems.hex_0b.hex_76.Thm_Kyprianou_Ch06_WorkerC_finiteLadderMeasurableMonotone
import Theorems.hex_a8.hex_ba.Thm_Kyprianou_Ch06_WorkerC_finiteLifetimeMultiplicativeSurvivalExp
import Theorems.hex_1d.hex_d9.Thm_Kyprianou_Ch06_WorkerC_genuineKilledLawFromRegeneration
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_01.hex_28.Thm_Kyprianou_Ch06_WorkerC_ladderObservablesMeasurable
import Theorems.hex_27.hex_b3.Thm_Kyprianou_Ch06_WorkerC_ladderStartsAtZeroIncludingKilling
import Theorems.hex_fc.hex_02.Thm_Kyprianou_Ch06_WorkerC_markedKilledLadderRegeneration
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_53.hex_ee.Thm_Kyprianou_Ch06_markedKilledLadderRegenerationNatural
import Mathlib
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem markedInfiniteLifetimeBivariateSubordinatorWithoutLevyFiltrationV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega) (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hM : IsIndependentlyMarkedMaximumClock P X L)
    (hfin : ∀ᵐ w ∂P, ∀ s : NNReal, inverseLocalTime L s w ≠ ⊤) :
    IsBivariateSubordinator P (fun r w => ((inverseLocalTime L r w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)) := by sorry
