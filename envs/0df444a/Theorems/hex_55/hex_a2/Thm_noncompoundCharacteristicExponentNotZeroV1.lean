-- Prove2me | Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
-- name    : noncompoundCharacteristicExponentNotZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:48:44.684281+00:00
-- url     : https://prove2.me/theorems/55a2e428-f5fb-5b38-86cc-fa9928098c03
-- title:
--   A noncompound Lévy process has a nonzero characteristic exponent
-- statement:
--   A real Lévy process that is not compound Poisson cannot have a characteristic exponent identically equal to zero.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem noncompoundCharacteristicExponentNotZeroV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hNC : ¬ IsCompoundPoissonProcess P X)
    (psi : ℝ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
      Complex.exp (-(↑(t:ℝ):ℂ) * psi theta)) :
    ∃ theta : ℝ, psi theta ≠ 0 := by sorry
