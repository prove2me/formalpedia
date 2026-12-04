-- Prove2me | Theorems.hex_93.hex_c4.Thm_exponentialClockExtensionPreservesLevyAndLocalTimesV1
-- name    : exponentialClockExtensionPreservesLevyAndLocalTimesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:53:18.045124+00:00
-- url     : https://prove2.me/theorems/93c48544-c5ad-5111-9b0a-95b405a508df
-- title:
--   Exponential-clock extension preserves the original Lévy process and local times
-- statement:
--   Extend any Lévy process and its two admissible maximum clocks by an independent exponential coordinate, preserving admissibility, finite-dimensional independence and original expectations, and expressing clock sampling by discounted occupation.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, marked regeneration

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_14.hex_1c.Thm_Kyprianou_Ch04_exercise46ExponentialDensityLaplaceV1
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem exponentialClockExtensionPreservesLevyAndLocalTimesV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : Real) (hq : 0 < q)
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → Real) (Lup Ldown : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hU : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hD : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown) :
    ∃ (mu : Measure NNReal) (hmu : IsProbabilityMeasure mu),
      let Q := P.prod mu
      let F' (t : NNReal) := (F t).comap (Prod.fst : Ω × NNReal → Ω)
      let X' (t : NNReal) (z : Ω × NNReal) := X t z.1
      IsRealLevyProcess Q X' ∧
      IsAdmissibleLocalTimeAtMaximum Q F' X' (fun t z => Lup t z.1) ∧
      IsAdmissibleLocalTimeAtMaximum Q F' (fun t z => -X' t z) (fun t z => Ldown t z.1) ∧
      (∀ t : NNReal, Q {z | t < z.2} = ENNReal.ofReal (Real.exp (-q*(t:Real)))) ∧
      (∀ (m : Nat) (times : Fin m → NNReal) (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        Q {z | z.2 ∈ B ∧ ∀ i, X' (times i) z ∈ A i} =
          Q {z | z.2 ∈ B} * Q {z | ∀ i, X' (times i) z ∈ A i}) ∧
      (∀ f : Ω → ℂ, (∫ z, f z.1 ∂Q) = ∫ w, f w ∂P) ∧
      (∀ K : Ω × NNReal → ENNReal, Measurable K →
        (∫⁻ z, K z ∂Q) = ENNReal.ofReal q *
          (∫⁻ w : Ω, ∫⁻ t : Real in Ioi 0,
             ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume ∂P)) := by sorry
