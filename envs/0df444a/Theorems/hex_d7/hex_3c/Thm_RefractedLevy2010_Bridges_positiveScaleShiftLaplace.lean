-- Prove2me | Theorems.hex_d7.hex_3c.Thm_RefractedLevy2010_Bridges_positiveScaleShiftLaplace
-- name    : RefractedLevy2010.Bridges.positiveScaleShiftLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:40:47.249861+00:00
-- url     : https://prove2.me/theorems/d73c1d46-bdde-560e-87f7-04b0d2a0c059
-- title:
--   A positive spatial scale shift multiplies its Laplace transform by an exponential
-- statement:
--   A positive spatial scale shift multiplies its Laplace transform by an exponential.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.positiveScaleShiftLaplace (W : ℝ → ℝ) (hW : ∀ x<0,W x=0)
    (θ y : ℝ) (hy : 0≤y)
    (hI : IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0)) :
    IntegrableOn (fun x => Real.exp (-θ*x)*W (x-y)) (Ioi 0) ∧
    tailLaplace (fun x => W (x-y)) θ 0 = Real.exp (-θ*y)*tailLaplace W θ 0  := by sorry
