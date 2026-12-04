-- Prove2me | Theorems.hex_63.hex_eb.Thm_actualMarkedInverseLadderKernelAnalyticDataV1
-- name    : actualMarkedInverseLadderKernelAnalyticDataV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:24:14.200342+00:00
-- url     : https://prove2.me/theorems/63ebc5d2-2c8d-543a-92f5-89eb119517ae
-- title:
--   Convolution law of the actual marked ladder time and height
-- statement:
--   For the irregular maximum with independent exponential marks, the surviving inverse local time and corresponding maximum define measurable subprobability convolution kernels. Near ladder level zero the pair is almost surely zero and alive. The kernel and its initial condition refer to the supplied clock, without assuming its filtration is a Lévy filtration.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, marked ladder kernels

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_f7.hex_db.Thm_Kyprianou_Ch06_continuousOrMarkedLocalTimeAtMaximumV2
import Theorems.hex_35.hex_d5.Thm_Kyprianou_Ch06_WorkerC_markedContactPrefixRegeneration
import Theorems.hex_c8.hex_ec.Thm_Kyprianou_Ch06_WorkerC_markedContactPathIndependence
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_bc.hex_1f.Thm_markedKilledLadderRegenerationFromIntrinsicContactPrefixV1
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem actualMarkedInverseLadderKernelAnalyticDataV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ici 0))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let Y (r : Real) (w : Omega) :=
      ((inverseLocalTime L r.toNNReal w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w).toNNReal)
    let S (r : Real) := {w | inverseLocalTime L r.toNNReal w ≠ ⊤}
    let K (r : Real) := Measure.map (Y r) (P.restrict (S r))
    (∀ r, Measurable (Y r)) ∧ (∀ r, MeasurableSet (S r)) ∧
      (∀ᵐ w ∂P, Y 0 w = (0,0) ∧ w ∈ S 0 ∧
        ContinuousWithinAt (fun r => Y r w) (Ici 0) 0 ∧
        ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, w ∈ S r) ∧
      (∀ r, K r univ ≤ 1) ∧
      ∀ s t : Real, 0 ≤ s → 0 ≤ t → K (s+t) =
        Measure.map (fun p : (NNReal × NNReal) × (NNReal × NNReal) => p.1 + p.2)
          ((K s).prod (K t)) := by sorry
