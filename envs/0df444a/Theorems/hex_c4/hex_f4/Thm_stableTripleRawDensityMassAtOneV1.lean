-- Prove2me | Theorems.hex_c4.hex_f4.Thm_stableTripleRawDensityMassAtOneV1
-- name    : stableTripleRawDensityMassAtOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:06:11.995121+00:00
-- url     : https://prove2.me/theorems/c4f444ac-2dba-53a7-aba2-ea89ac6bd626
-- title:
--   Stable first-passage triple power density total mass
-- statement:
--   Evaluate the total mass of the unnormalised three-variable stable passage kernel at barrier 1 by successive tail and Beta integrals. The two one-dimensional analytic evaluations are supplied as exact premises.
-- source:
--   Doney and Kyprianou (2006), Example 7.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem stableTripleRawDensityMassAtOneV1
    (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hBetaPrime : ∀ y : ℝ, 0 < y →
      (∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s^(b-1) / (s+y)^(a+b)) ∂volume) =
        ENNReal.ofReal ((y^(-a)*Real.Gamma a*Real.Gamma b)/Real.Gamma (a+b)))
    (hBetaOuter : (∫⁻ y : ℝ in Icc 0 1, ENNReal.ofReal ((1-y)^(a-1)*y^(-a)) ∂volume) =
      ENNReal.ofReal (Real.pi / Real.sin (Real.pi*a))) :
    (∫⁻ y : ℝ in Icc 0 1, (∫⁻ v : ℝ in Ici y, (∫⁻ u : ℝ in Ioi 0,
       ENNReal.ofReal ((1-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+(a+b)))) ∂volume) ∂volume) ∂volume)
      = ENNReal.ofReal ((Real.pi / Real.sin (Real.pi*a)) *
          (Real.Gamma a * Real.Gamma b / Real.Gamma (a+b+1))) := by sorry
