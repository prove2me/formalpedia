-- Prove2me | Theorems.hex_60.hex_f4.Thm_RectangleArgument_boundaryIntegral_logDeriv_eq_zero
-- name    : RectangleArgument.boundaryIntegral_logDeriv_eq_zero
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:38:38.359681+00:00
-- url     : https://prove2.me/theorems/60f41527-5092-5cb2-bbac-35f7e5d3677f
-- title:
--   Boundary integral of a nonvanishing logarithmic derivative vanishes on a rectangle
-- statement:
--   If $g$ is analytic and nonvanishing on a closed complex rectangle and on a neighborhood of it, then the positively oriented boundary integral of $\operatorname{logDeriv} g$ is zero. This is local Cauchy–Goursat only; it does not totalize or vanish a global zero count.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: RectangleArgument.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib

open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction
noncomputable section
namespace RectangleArgument
/-- The positively oriented boundary integral over the rectangle with opposite
corners `z` and `w`, in the same normal form as Mathlib's rectangle theorems. -/
def boundaryIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x in z.re..w.re, F (x + z.im * Complex.I)) -
      (∫ x in z.re..w.re, F (x + w.im * Complex.I)) +
    Complex.I • (∫ y in z.im..w.im, F (w.re + y * Complex.I)) -
      Complex.I • (∫ y in z.im..w.im, F (z.re + y * Complex.I))
end RectangleArgument

open RectangleArgument


theorem RectangleArgument.boundaryIntegral_logDeriv_eq_zero {g : ℂ → ℂ} {z w : ℂ}
    {R : Set ℂ} (hR : R = [[z.re, w.re]] ×ℂ [[z.im, w.im]])
    (hg : AnalyticOnNhd ℂ g R) (hne : ∀ x ∈ R, g x ≠ 0) :
    boundaryIntegral (logDeriv g) z w = 0 := by sorry
