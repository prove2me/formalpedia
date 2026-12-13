-- Prove2me | Theorems.hex_b2.hex_7c.Thm_RefractedLevy2010_Bridges_creepingBudgetFromHazardOperator
-- name    : RefractedLevy2010.Bridges.creepingBudgetFromHazardOperator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:41:58.036221+00:00
-- url     : https://prove2.me/theorems/b27cbb74-1f4f-5a23-b16d-ce647ebbca32
-- title:
--   The jump hazard transport algebra leaves precisely the Gaussian creeping term
-- statement:
--   The jump hazard transport algebra leaves precisely the Gaussian creeping term.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.creepingBudgetFromHazardOperator (W V : ℝ → ℝ) (q δ b r x a k : ℝ)
    (I : ℝ) (hc : tailLaplace (deriv W) r b ≠ 0)
    (hW : IntervalIntegrable (fun z => V (x-z)*W z) volume b x)
    (hD : IntervalIntegrable (fun z => V (x-z)*deriv W z) volume b x)
    (hDD : IntervalIntegrable (fun z => k*(V (x-z)*iteratedDeriv 2 W z)) volume b x)
    (hTr : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi b))
    (hDr : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi b))
    (hDDr : IntegrableOn (fun z => k*(Real.exp (-r*z)*iteratedDeriv 2 W z)) (Ioi b))
    (hHazard : I =
      (Z W q x-a*W x-k*deriv W x) +
      δ*(∫ z in b..x,V (x-z)*(q*W z-a*deriv W z-k*iteratedDeriv 2 W z)) -
      w W V δ b x 0 / tailLaplace (deriv W) r b *
        tailLaplace (fun z => q*W z-a*deriv W z-k*iteratedDeriv 2 W z) r b) :
    z W V q δ b x - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b x 0-I =
      k*(deriv W x+δ*(∫ z in b..x,V (x-z)*iteratedDeriv 2 W z) -
        tailLaplace (iteratedDeriv 2 W) r b/tailLaplace (deriv W) r b*w W V δ b x 0)  := by sorry
