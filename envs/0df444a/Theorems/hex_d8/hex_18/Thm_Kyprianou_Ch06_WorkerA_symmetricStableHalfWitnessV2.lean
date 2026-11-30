-- Prove2me | Theorems.hex_d8.hex_18.Thm_Kyprianou_Ch06_WorkerA_symmetricStableHalfWitnessV2
-- name    : Kyprianou.Ch06.WorkerA.symmetricStableHalfWitnessV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:45:39.336824+00:00
-- url     : https://prove2.me/theorems/d818bb14-caf7-59fe-ad9a-4327dc6ca354
-- title:
--   Symmetric half-stable bounded variation zero-drift witness on a probability space
-- statement:
--   Symmetric half-stable bounded variation zero-drift witness on a probability space. Arbitrary measurable sample spaces replace the impossible raw uncountable product; the exact transforms, bounded variation, physical zero drift and half-line regularity are retained.
-- source:
--   Kyprianou (2006), Exercise 6.1, printed pp. 174–175; correction of raw-product measurable space.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.symmetricStableHalfWitnessV2 :
  ∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (X : NNReal → Omega → Real),
        IsProbabilityMeasure P ∧
        IsRealLevyProcess P X ∧
        (∀ t, Measurable (X t)) ∧
        (∀ (t : NNReal) (theta : Real),
          (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
            Complex.exp (↑(-(t : Real) * (|theta| ^ (1 / 2 : Real))) : Complex)) ∧
        IsRegularFor P X 0 (Set.Ioi 0) ∧
        IsRegularFor P X 0 (Set.Iio 0) ∧
        (∀ᵐ w ∂P, ∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
          ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
            StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n, |X (times i.succ) w - X (times i.castSucc) w|) ≤ C) ∧
        (∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
          IsLevyKhintchineTriplet P X b sigma2 nu ∧ sigma2 = 0 ∧
          (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ ∧
          b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu = 0) := by
  sorry
