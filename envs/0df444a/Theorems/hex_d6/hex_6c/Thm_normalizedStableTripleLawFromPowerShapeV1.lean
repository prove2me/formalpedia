-- Prove2me | Theorems.hex_d6.hex_6c.Thm_normalizedStableTripleLawFromPowerShapeV1
-- name    : normalizedStableTripleLawFromPowerShapeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:17:55.174765+00:00
-- url     : https://prove2.me/theorems/d66c25f5-5b09-52fd-a41d-18fe5be5a489
-- title:
--   Total probability fixes the stable triple-jump constant
-- statement:
--   When the stable first-passage rectangle law has the specified power density up to a positive factor, total probability at barrier one fixes that factor. The Beta-prime and Euler Beta integrals give the exact sine and Gamma normalizing coefficient.
-- source:
--   Kyprianou (2006), Exercise 7.4(iv): stable triple-law normalizer.

import Theorems.hex_c4.hex_f4.Thm_stableTripleRawDensityMassAtOneV1
import Theorems.hex_45.hex_81.Thm_betaPrimePowerKernelLIntegralV1
import Theorems.hex_05.hex_81.Thm_stableTripleOuterBetaReflectionV1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem normalizedStableTripleLawFromPowerShapeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ → Set ℝ → Set ℝ → Set ℝ → Set Ω)
    (a b C : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hC : 0 < C)
    (h1 : P (B 1 univ univ univ) = 1)
    (hShape : ∀ x : ℝ, 0 < x → ∀ (Au Av Ay : Set ℝ),
      MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      P (B x Au Av Ay) = ENNReal.ofReal C *
        (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
          (∫⁻ v : ℝ in Av ∩ Ici y,
            (∫⁻ u : ℝ in Au ∩ Ioi 0,
              ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+(a+b)))) ∂volume) ∂volume) ∂volume)) :
    C = (Real.sin (Real.pi*a)/Real.pi)*(Real.Gamma (a+b+1)/(Real.Gamma a*Real.Gamma b)) ∧
    ∀ x : ℝ, 0 < x → ∀ (Au Av Ay : Set ℝ),
      MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      P (B x Au Av Ay) =
        ENNReal.ofReal ((Real.sin (Real.pi*a)/Real.pi)*(Real.Gamma (a+b+1)/(Real.Gamma a*Real.Gamma b))) *
        (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
          (∫⁻ v : ℝ in Av ∩ Ici y,
            (∫⁻ u : ℝ in Au ∩ Ioi 0,
              ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+(a+b)))) ∂volume) ∂volume) ∂volume) := by sorry
