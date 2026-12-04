-- Prove2me | Theorems.hex_bf.hex_92.Thm_exercise71PartIIWithMeasurableClockFromExactPositiveJumpMomentV1
-- name    : exercise71PartIIWithMeasurableClockFromExactPositiveJumpMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T05:46:23.161005+00:00
-- url     : https://prove2.me/theorems/bf924672-823e-54b0-b9b2-e2e9c214e471
-- title:
--   exercise71PartIIWithMeasurableClockFromExactPositiveJumpMomentV1
-- statement:
--   Automatically extracted helper theorem exercise71PartIIWithMeasurableClockFromExactPositiveJumpMomentV1 from oversized parent candidate 540bc4941e505cbaf96bc9d8b9230221a769d47430a05e68e830dfaf331317f2.
-- source:
--   candidate-decomposition:509b716b-91a4-56fc-8b7c-dccedb6dc2b0:540bc4941e505cbaf96bc9d8b9230221a769d47430a05e68e830dfaf331317f2

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter ProbabilityTheory Classical Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem exercise71PartIIWithMeasurableClockFromExactPositiveJumpMomentV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (n : ℕ) (hn : 1 ≤ n)
    (hMoment : (∫⁻ x : ℝ in Ioi 1, ENNReal.ofReal (x^n) ∂Pi) < ⊤)
    (e : ℝ → Omega → NNReal)
    (he : ∀ q : ℝ, 0 < q → AEMeasurable (e q) P)
    (hE : ∀ q : ℝ, 0 < q →
       (∀ t : NNReal, P {w | t < e q w} =
         ENNReal.ofReal (Real.exp (-q*(t:ℝ)))) ∧
       (∀ (m : ℕ) (ts : Fin m → NNReal) (A : Fin m → Set ℝ) (B : Set NNReal),
         (∀ i, MeasurableSet (A i)) → MeasurableSet B →
         P {w | e q w ∈ B ∧ ∀ i, X (ts i) w ∈ A i} =
         P {w | e q w ∈ B} * P {w | ∀ i, X (ts i) w ∈ A i})) :
    ∀ q : ℝ, 0 < q → Integrable (fun w => (runningMaximum X (e q w) w)^n) P := by sorry
