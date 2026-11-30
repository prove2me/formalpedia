-- Prove2me | Theorems.hex_97.hex_4f.Thm_Kyprianou_Ch06_WorkerA_positiveStableHalfWitnessV2
-- name    : Kyprianou.Ch06.WorkerA.positiveStableHalfWitnessV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:45:41.149849+00:00
-- url     : https://prove2.me/theorems/974f002d-cdf6-5437-89b9-94f9ac85bc9f
-- title:
--   Positive half-stable bounded variation zero-drift witness on a probability space
-- statement:
--   Positive half-stable bounded variation zero-drift witness on a probability space. Arbitrary measurable sample spaces replace the impossible raw uncountable product; the exact transforms, bounded variation, physical zero drift and half-line regularity are retained.
-- source:
--   Kyprianou (2006), Exercise 6.1, printed pp. 174–175; correction of raw-product measurable space.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.positiveStableHalfWitnessV2 :
  ∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (X : NNReal → Omega → Real),
        IsProbabilityMeasure P ∧
        IsRealLevyProcess P X ∧
        (∀ t, Measurable (X t)) ∧
        (∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
          Integrable (fun w => Real.exp (-(lambda * X t w))) P ∧
          (∫ w, Real.exp (-(lambda * X t w)) ∂P) =
            Real.exp (-(t : Real) * (lambda ^ (1 / 2 : Real)))) ∧
        IsRegularFor P X 0 (Set.Ioi 0) ∧
        IsIrregularFor P X 0 (Set.Iio 0) ∧
        (∀ᵐ w ∂P, ∀ t : NNReal, 0 ≤ X t w) ∧
        (∀ᵐ w ∂P, ∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
          ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
            StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n, |X (times i.succ) w - X (times i.castSucc) w|) ≤ C) ∧
        (∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
          IsLevyKhintchineTriplet P X b sigma2 nu ∧ sigma2 = 0 ∧
          (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ ∧
          b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu = 0) := by
  sorry
