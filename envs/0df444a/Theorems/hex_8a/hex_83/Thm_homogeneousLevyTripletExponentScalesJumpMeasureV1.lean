-- Prove2me | Theorems.hex_8a.hex_83.Thm_homogeneousLevyTripletExponentScalesJumpMeasureV1
-- name    : homogeneousLevyTripletExponentScalesJumpMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:53:37.079631+00:00
-- url     : https://prove2.me/theorems/8a83e3de-9b68-5bc8-8972-d30ed4d81d2c
-- title:
--   A homogeneous Lévy exponent gives spatially homogeneous jump intensity
-- statement:
--   Compare the actual spatially dilated Lévy triplet to the time-dilated triplet, using the exact strict-truncation compensation and uniqueness. If Ψ(rθ)=r^α Ψ(θ), dilation of the underlying Lévy measure by r equals multiplication of its intensity by r^α.
-- source:
--   Lévy–Khintchine uniqueness; Kyprianou (2006), Exercise 7.4(iv).

import Theorems.hex_4b.hex_3e.Thm_ProbabilityTheory_LevyTriplet_eq_of_exponent_eq
import Theorems.hex_d9.hex_c1.Thm_positiveDilationPreservesRawLevyInputsV1
import Theorems.hex_dd.hex_b0.Thm_strictTruncationLevyJumpIntegralUnderPositiveSpatialDilationV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem homogeneousLevyTripletExponentScalesJumpMeasureV1
    (η : LevyTriplet) (α : ℝ)
    (hK : ∀ θ, Integrable (levyExponentIntegrand θ) η.jumpMeasure)
    (hScale : ∀ r θ : ℝ, 0 < r →
      η.exponent (r*θ) = ((r^α:ℝ):ℂ)*η.exponent θ) :
    ∀ r : ℝ, 0 < r → Measure.map (fun z : ℝ => r*z) η.jumpMeasure =
      ENNReal.ofReal (r^α) • η.jumpMeasure := by sorry
