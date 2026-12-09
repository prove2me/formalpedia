-- Prove2me | Theorems.hex_7e.hex_a9.Thm_Noba2021_Bridges_stoppingBarrierCashHarmonic
-- name    : Noba2021.Bridges.stoppingBarrierCashHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:19:02.452665+00:00
-- url     : https://prove2.me/theorems/7ea96b01-45d4-5b85-8b59-64cd6b426a34
-- title:
--   Exact stopped harmonicity of both discounted barrier cash streams
-- statement:
--   Before the first regulation opportunity the pathwise translated cash retains initial overshoot atoms. The stopped observable–future product law identifies the conditional future values at the random exit reserve.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0f.hex_27.Thm_Noba2021_Bridges_canonicalBarrierCashMatchesModel
import Theorems.hex_2e.hex_14.Thm_Noba2021_Bridges_canonicalCashAfterSilentAnchor
import Theorems.hex_38.hex_2b.Thm_Noba2021_Bridges_stoppedStateFutureDiscountedKernel
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_74.hex_f5.Thm_Noba2021_Bridges_bandContainedPrefixNoCash
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stoppingBarrierCashHarmonic {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a q x : ℝ) (ha : 0 < a) (hq : 0 < q)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (hBefore : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t:WithTop ℝ≥0)<τ ω → x+M.X t ω∈Icc 0 a)
    (hValue : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      τ ω=(s:WithTop ℝ≥0) → U ω=x+M.X s ω) :
    dividendNPV P q (barrier M a x)=∫⁻ ω,
      ENNReal.ofReal (disc q (τ ω))*dividendNPV P q (barrier M a (U ω)) ∂P ∧
    injectionNPV P q (barrier M a x)=∫⁻ ω,
      ENNReal.ofReal (disc q (τ ω))*injectionNPV P q (barrier M a (U ω)) ∂P := by sorry
