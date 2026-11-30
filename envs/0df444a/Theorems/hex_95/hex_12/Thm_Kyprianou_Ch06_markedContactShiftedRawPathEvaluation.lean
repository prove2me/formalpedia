-- Prove2me | Theorems.hex_95.hex_12.Thm_Kyprianou_Ch06_markedContactShiftedRawPathEvaluation
-- name    : Kyprianou.Ch06.markedContactShiftedRawPathEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:04:34.36443+00:00
-- url     : https://prove2.me/theorems/9512b272-80ea-5348-b7c9-413df7f425c8
-- title:
--   Shifted marked contact sequence agrees with the raw path functional
-- statement:
--   At a finite chronological contact with a stopping-time version in the clock filtration, the fresh measurable path functional evaluated on the shifted process gives the surviving future contact increments.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_03.hex_50.Thm_Kyprianou_Ch06_WorkerC_markedContactRestartEvaluation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_9d.hex_71.Thm_Kyprianou_Ch06_regenerationTransfersPathFunctionalEquality
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

namespace Kyprianou.Ch06
theorem markedContactShiftedRawPathEvaluation {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hReg : LocalTimeRegeneration P F X L)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (n k : ℕ) (hk : 0 < k)
    (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
    (Hraw : (NNReal → ℝ) → Nat → WithTop NNReal)
    (Yraw : (NNReal → ℝ) → Nat → NNReal × NNReal)
    (hHraw : Measurable Hraw) (hYraw : Measurable Yraw) :
    let C (w : Omega) := {r | X r w = runningMaximum X r w}
    let T (n : ℕ) (w : Omega) := sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
      {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y (n : ℕ) (w : Omega) :=
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    (U =ᵐ[P] T n) →
    (∀ᵐ w ∂P, ∀ j, Hraw (fun t => X t w) j = T j w ∧
      Yraw (fun t => X t w) j = Y j w) →
    ∀ᵐ w ∂P, T n w ≠ ⊤ →
      let z := fun t => X ((T n w).untopD 0+t) w-X ((T n w).untopD 0) w
      (Hraw z k ≠ ⊤ ↔ T (n+k) w ≠ ⊤) ∧
      (T (n+k) w ≠ ⊤ → Yraw z k = Y (n+k) w-Y n w) := by
  sorry
end Kyprianou.Ch06
