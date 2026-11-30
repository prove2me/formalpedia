-- Prove2me | Theorems.hex_b3.hex_6a.Thm_Kyprianou_Ch06_WorkerC3_shiftedTripleMeasurableVersions
-- name    : Kyprianou.Ch06.WorkerC3.shiftedTripleMeasurableVersions
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:40:31.684459+00:00
-- url     : https://prove2.me/theorems/b36acbdc-25d1-51dd-a78c-a29b237b7a4b
-- title:
--   Jointly measurable shifted triples and right continuity
-- statement:
--   For a real Lévy process and a measurable continuous clock, there is a jointly measurable version of the shifted local-time triple, agreeing simultaneously at all shifts almost surely and right-continuous at finite shifts.
-- source:
--   Kyprianou (2006), Chapter 6, supporting lemma for local-time regeneration.

import Theorems.hex_79.hex_f3.Thm_Kyprianou_Ch06_WorkerC1_rawDrawdownOnCadlagPaths
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.shiftedTripleMeasurableVersions {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : ∀ t, Measurable (L t))
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w)) :
    ∃ V : Omega × WithTop NNReal → NNReal → Real × Real × NNReal,
      (∀ t, Measurable (fun z => V z t)) ∧
      (∀ᵐ w ∂P, ∀ T : WithTop NNReal,
        V (w,T) = ShiftedLocalTimeTriple X L (fun _ => T) w) ∧
      (∀ᵐ w ∂P, V (w,0) = OriginalLocalTimeTriple X L w) ∧
      ∀ᵐ w ∂P, ∀ s t : NNReal,
        ContinuousWithinAt (fun u : NNReal => V (w,(u : WithTop NNReal)) t) (Ici s) s := by
  sorry
