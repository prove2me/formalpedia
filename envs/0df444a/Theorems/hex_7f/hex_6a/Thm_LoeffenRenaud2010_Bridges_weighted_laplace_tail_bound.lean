-- Prove2me | Theorems.hex_7f.hex_6a.Thm_LoeffenRenaud2010_Bridges_weighted_laplace_tail_bound
-- name    : LoeffenRenaud2010.Bridges.weighted_laplace_tail_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:49:54.364396+00:00
-- url     : https://prove2.me/theorems/7f6a7a3b-9ac0-54bf-92bd-475701ab2544
-- title:
--   A heavier Laplace tilt bounds weighted tails exponentially
-- statement:
--   Compare two Laplace parameters on a positive tail and bound it by the lighter tilt on the whole half-line.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.weighted_laplace_tail_bound (f : ℝ → ℝ) (a b R : ℝ) (hab : a ≤ b) (hR : 0 ≤ R)
    (hf : ∀ x > 0, 0 ≤ f x)
    (hI : IntegrableOn (fun x => Real.exp (-a*x)*f x) (Ioi 0)) :
    IntegrableOn (fun x => Real.exp (-b*x)*f x) (Ioi R) ∧
    (∫ x in Ioi R, Real.exp (-b*x)*f x) ≤
      Real.exp (-(b-a)*R)*(∫ x in Ioi (0 : ℝ), Real.exp (-a*x)*f x) := by
  sorry
