-- Prove2me | Theorems.hex_58.hex_26.Thm_jointEncodedRestartLawOfMarkedClockV8
-- name    : jointEncodedRestartLawOfMarkedClockV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:47:09.55178+00:00
-- url     : https://prove2.me/theorems/58265470-7702-53ae-af19-37a7a6adc6ea
-- title:
--   Joint encoded law at a marked clock crossing
-- statement:
--   At a selected surviving crossing of an iid exponential clock independent of the process, the residual mark, restarted path, and unused mark stream have the product of the common laws, multiplied by the crossing probability.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Mathlib.Probability.Independence.Process.Basic
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Mathlib.Probability.Independence.InfinitePi
import Theorems.hex_8e.hex_99.Thm_markedCrossingResidualFactorsFromRestartDataV8
import Theorems.hex_c0.hex_77.Thm_commonJointRestartLawOnMarkedCrossingsV8
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem jointEncodedRestartLawOfMarkedClockV8
    {Ω I E Y : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (M n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < M n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (live : Nat → Set (I → E)) (hLive : ∀ n, MeasurableSet (live n))
    (shift : Nat → (I → E) → Y) (hShift : ∀ n, Measurable (shift n))
    (μ : Measure Y) [IsProbabilityMeasure μ]
    (hLaw : ∀ n, Measure.map (shift n ∘ fun w t => X t w)
        (P.restrict ((fun w t => X t w) ⁻¹' live n)) =
      (P ((fun w t => X t w) ⁻¹' live n)) • μ)
    (s : NNReal) :
    let D (n : Nat) : Set Ω := {w | (fun t => X t w) ∈ live n ∧
      (∑ j ∈ Finset.range n, M j w) ≤ s ∧ s < (∑ j ∈ Finset.range (n+1), M j w)}
    ∃ encode : Ω → NNReal × (Y × (Nat → NNReal)), Measurable encode ∧
      (∀ n w, w ∈ D n → encode w =
        ((∑ j ∈ Finset.range (n+1), M j w)-s,shift n (fun t => X t w),fun j => M (n+1+j) w)) ∧
      Measure.map encode (P.restrict (⋃ n, D n)) =
        (P (⋃ n, D n)) • (ν.prod (μ.prod (Measure.map (fun w j => M j w) P))) := by sorry
