-- Prove2me | Theorems.hex_79.hex_e9.Thm_stableTripleSeparateRenewalAndJumpConstantsV1
-- name    : stableTripleSeparateRenewalAndJumpConstantsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:09:06.68972+00:00
-- url     : https://prove2.me/theorems/79e9b983-8eb5-55b2-a216-eeda5c95e113
-- title:
--   Separate the three constant factors in a stable passage density
-- statement:
--   On the stable passage support, the ascending height, descending height and jump-intensity power factors are nonnegative. Their positive constants can be combined and pulled out of the three nonnegative integrals, leaving the rectangular power kernel of Exercise 7.4(iv).
-- source:
--   Kyprianou (2006), Exercise 7.4(iv): stable triple-density factors.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem stableTripleSeparateRenewalAndJumpConstantsV1
    (x a b α C D J : ℝ) (hC : 0 < C) (hD : 0 < D) (hJ : 0 < J)
    (Au Av Ay : Set ℝ) (hu : MeasurableSet Au) (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
      (∫⁻ v : ℝ in Av ∩ Ici y,
        (∫⁻ u : ℝ in Au ∩ Ioi 0,
          ENNReal.ofReal (C*(x-y)^(a-1)) * ENNReal.ofReal (D*(v-y)^(b-1)) *
            ENNReal.ofReal (J*(u+v)^(-α-1)) ∂volume) ∂volume) ∂volume)
    = ENNReal.ofReal (C*D*J) *
      (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
        (∫⁻ v : ℝ in Av ∩ Ici y,
          (∫⁻ u : ℝ in Au ∩ Ioi 0,
            ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+α))) ∂volume) ∂volume) ∂volume) := by sorry
