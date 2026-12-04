-- Prove2me | Theorems.hex_5f.hex_24.Thm_jointEncodedRestartLawUnderPrefixSelectionV9
-- name    : jointEncodedRestartLawUnderPrefixSelectionV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:37:52.803578+00:00
-- url     : https://prove2.me/theorems/5f2448e2-554d-5606-8d1a-a605a08af898
-- title:
--   Encoded marked restart law conditioned on observable prefixes
-- statement:
--   At an exponential-marked clock crossing, the residual, restarted path and unused marks jointly have the common product law after any measurable joint test of earlier marks and path history, provided the restarted path factors from that history at each chronological stage.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_3d.hex_b4.Thm_restartPathAndUnusedMarksUnderMixedSelectionV9
import Mathlib.Probability.Independence.Process.Basic
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Mathlib.Probability.Independence.InfinitePi
import Theorems.hex_8e.hex_99.Thm_markedCrossingResidualFactorsFromRestartDataV8
import Theorems.hex_c0.hex_77.Thm_commonJointRestartLawOnMarkedCrossingsV8
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem jointEncodedRestartLawUnderPrefixSelectionV9
    {Ω I E Y K : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Y] [MeasurableSpace K]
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
    (history : Nat → (I → E) → K) (hHistory : ∀ n, Measurable (history n))
    (select : Nat → Set ((Nat → NNReal) × K))
    (hSelect : ∀ n, MeasurableSet (select n))
    (hLaw : ∀ n (U : Set K), MeasurableSet U →
      Measure.map (shift n ∘ fun w t => X t w)
        (P.restrict ((fun w t => X t w) ⁻¹' ((history n) ⁻¹' U ∩ live n))) =
      (P ((fun w t => X t w) ⁻¹' ((history n) ⁻¹' U ∩ live n))) • μ)
    (s : NNReal) :
    let D (n : Nat) : Set Ω := {w | (fun t => X t w) ∈ live n ∧
      (∑ j ∈ Finset.range n, M j w) ≤ s ∧ s < (∑ j ∈ Finset.range (n+1), M j w) ∧
      ((fun j => if j < n then M j w else (0 : NNReal)),history n (fun t => X t w)) ∈ select n}
    ∃ encode : Ω → NNReal × (Y × (Nat → NNReal)), Measurable encode ∧
      (∀ n w, w ∈ D n → encode w =
        ((∑ j ∈ Finset.range (n+1), M j w)-s,shift n (fun t => X t w),fun j => M (n+1+j) w)) ∧
      Measure.map encode (P.restrict (⋃ n, D n)) =
        (P (⋃ n, D n)) • (ν.prod (μ.prod (Measure.map (fun w j => M j w) P))) := by sorry
