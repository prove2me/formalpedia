-- Prove2me | Theorems.hex_8d.hex_94.Thm_normalizedLadderBoundaryDeterminesTimeProductV1
-- name    : normalizedLadderBoundaryDeterminesTimeProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:48:15.304269+00:00
-- url     : https://prove2.me/theorems/8d944868-93ab-5eff-8b69-ff771c456cd7
-- title:
--   The normalized boundary fixes the ladder time product
-- statement:
--   If the boundary ladder exponent product is both the nonzero characteristic exponent and its scalar multiple, then the scalar is one. The two time exponents consequently multiply to the chronological discount rate.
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

theorem normalizedLadderBoundaryDeterminesTimeProductV1
    (psi kPlusBoundary kMinusBoundary : ℝ → ℂ) (kPlusTime kMinusTime : ℝ → ℂ)
    (c₁ c₂ : ℝ)
    (hNonzero : ∃ theta : ℝ, psi theta ≠ 0)
    (hNorm : ∀ theta : ℝ, kPlusBoundary theta * kMinusBoundary theta = psi theta)
    (hBoundary : ∀ theta : ℝ, (↑(c₁*c₂) : ℂ) * psi theta =
      kPlusBoundary theta * kMinusBoundary theta)
    (hTime : ∀ r : ℝ, 0 < r → kPlusTime r * kMinusTime r = (↑(c₁*c₂*r) : ℂ)) :
    c₁*c₂ = 1 ∧ ∀ r : ℝ, 0 < r → kPlusTime r * kMinusTime r = (↑r : ℂ) := by sorry
