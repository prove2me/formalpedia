-- Prove2me | Theorems.hex_ac.hex_0d.Thm_rogozinBetaPrimeDensityCumulativeV1
-- name    : rogozinBetaPrimeDensityCumulativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:17:16.365888+00:00
-- url     : https://prove2.me/theorems/ac0dd0ea-523b-5e58-b739-2f02b4954b05
-- title:
--   Cumulative law of the scaled beta-prime density
-- statement:
--   Integrating the beta-prime overshoot density from zero to y gives the cumulative kernel at y divided by the positive distance a, for every y at least zero and every parameter p strictly between zero and one.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
import Theorems.hex_92.hex_87.Thm_LanglandsTunnell_integrableOn_and_integral_cpow_mul_one_add_cpow_neg_eq_betaIntegral
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem rogozinBetaPrimeDensityCumulativeV1 (p a y : ℝ) (hp : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hy : 0 ≤ y) :
    (∫⁻ t in Ioc (0:ℝ) y,
      ENNReal.ofReal (Real.sin (Real.pi*p)/Real.pi * a^p * t^(-p)/(a+t))) =
      ENNReal.ofReal (rogozinPhi p (y/a)) := by sorry
