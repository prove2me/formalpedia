-- Prove2me | Theorems.hex_be.hex_3d.Thm_Kyprianou_Ch06_Bridges_actualJointTerminalMeshConvergenceV2
-- name    : Kyprianou.Ch06.Bridges.actualJointTerminalMeshConvergenceV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T04:56:41.019697+00:00
-- url     : https://prove2.me/theorems/be3d6713-f2b2-565c-9c0c-7dcee7406b86
-- title:
--   Actual complex joint terminal inverse-clock mesh convergence
-- statement:
--   At an independent exponential observation horizon, the difference of the consecutive survival-weighted inverse-clock mesh rewards converges in expectation to the joint Laplace transform of the completed maximum epoch and height. The process has fixed-level atomlessness for almost every positive time, and the inverse clock starts at zero almost surely.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Theorems.hex_a6.hex_4e.Thm_Kyprianou_Ch06_Bridges_terminalLiveInverseMeshEpochLimitV2
import Theorems.hex_d7.hex_84.Thm_Kyprianou_Ch06_Bridges_measurableUniversalCompletedMaximumPairV2
import Theorems.hex_fc.hex_32.Thm_Kyprianou_Ch06_Bridges_fixedLevelAtomlessnessUniqueCompletedExtremaV2
import Theorems.hex_41.hex_59.Thm_Kyprianou_Ch06_Bridges_independentExponentialProductLevyObservationV2
import Theorems.hex_55.hex_6c.Thm_Kyprianou_Ch06_Bridges_canonicalUniqueCompletedEpochContactV2
import Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
import Theorems.hex_59.hex_00.Thm_Kyprianou_Ch06_independentExponentialClockCoordinateLaw
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Theorems.hex_0e.hex_90.Thm_Kyprianou_Ch06_finiteHorizonInverseMeshPathLimit
import Theorems.hex_8b.hex_cb.Thm_Kyprianou_Ch06_exponentialProductSurvivalWeightedReward
import Theorems.hex_83.hex_b8.Thm_Kyprianou_Ch06_antitoneProductExponentialHorizonLeftContinuous
import Theorems.hex_e1.hex_ed.Thm_Kyprianou_Ch06_independentExponentialClockSupremumRewardTransport
import Theorems.hex_4e.hex_ab.Thm_Kyprianou_Ch06_terminalSingleCellMeshIntegralLimit
import Theorems.hex_31.hex_dd.Thm_Kyprianou_Ch06_inverseClockApproximatesStrictRecordBeforeHorizon
import Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Kyprianou.Ch06 ProbabilityTheory

theorem Kyprianou.Ch06.Bridges.actualJointTerminalMeshConvergenceV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p : Real) (alpha beta : Complex) (hp : 0 < p)
    (ha : 0 ≤ alpha.re) (hb : 0 ≤ beta.re)
    (hK0 : (∫ w, let tau := inverseLocalTime L 0 w
        if tau = ⊤ then (0:Real) else Real.exp (-p*((tau.untopD 0:NNReal):Real)) ∂P) = 1)
    (hAtom : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | X r.toNNReal w = x} = 0)
    (e : Omega → NNReal) (he : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, (
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        if tau = ⊤ then (0:Complex) else Complex.exp (-((p:Complex)+alpha)*↑((tau.untopD 0:NNReal):ℝ) -
          beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) -
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tauNext.untopD 0:NNReal):ℝ) -
          alpha*↑((tau.untopD 0:NNReal):ℝ) - beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ w, Complex.exp (-alpha*↑((sSup {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u:Real)-(r:Real)| < eps ∧ runningMaximum X (e w) w-eps < X u w}:NNReal):Real)
        -beta*↑(runningMaximum X (e w) w)) ∂P)) := by
  sorry
