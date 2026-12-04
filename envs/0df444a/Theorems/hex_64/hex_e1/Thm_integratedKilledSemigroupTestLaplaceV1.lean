-- Prove2me | Theorems.hex_64.hex_e1.Thm_integratedKilledSemigroupTestLaplaceV1
-- name    : integratedKilledSemigroupTestLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:27:04.469154+00:00
-- url     : https://prove2.me/theorems/64e17fac-ac86-5913-962a-b250f5818dfa
-- title:
--   Integrating an exponential killed-semigroup test gives the reciprocal rate
-- statement:
--   If a potential measure is the integral over nonnegative parameter times of a measurable measure-valued kernel and a nonnegative measurable test of each kernel section has exponential decay with rate a, its potential integral is the extended reciprocal of a. In particular the test may be the joint time-height Laplace weight.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Mathlib.MeasureTheory.Measure.GiryMonad
import Theorems.hex_ab.hex_79.Thm_Kyprianou_Ch05_killedPotential_expNeg_setLintegral
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem integratedKilledSemigroupTestLaplaceV1
    {E : Type} [MeasurableSpace E] (K : ℝ → Measure E)
    (hK : Measurable K) (U : Measure E)
    (hU : ∀ B : Set E, MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, K s B ∂volume)
    (f : E → ENNReal) (hf : Measurable f)
    (a : ℝ) (ha : 0 ≤ a)
    (hSem : ∀ s : ℝ, 0 ≤ s →
      (∫⁻ z, f z ∂K s) = ENNReal.ofReal (Real.exp (-a*s))) :
    (∫⁻ z, f z ∂U) = (ENNReal.ofReal a)⁻¹ := by sorry
