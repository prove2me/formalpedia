-- Prove2me | Theorems.hex_6f.hex_13.Thm_RefractedLevy2010_Bridges_finiteScaleIntegral
-- name    : RefractedLevy2010.Bridges.finiteScaleIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:31.512467+00:00
-- url     : https://prove2.me/theorems/6f138879-3360-5355-9150-117de9c566c9
-- title:
--   Primitive of a finite exponential scale sum
-- statement:
--   Primitive of a finite exponential scale sum.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.finiteScaleIntegral {ι : Type*} [Fintype ι] (E ρ : ι → ℝ)
    (V : ℝ → ℝ) (hV : ∀ t ≥ (0:ℝ),V t=∑ j,E j*Real.exp (ρ j*t))
    (hρ : ∀ j,ρ j≠0) (x : ℝ) (hx : 0≤x) :
    (∫ t in (0:ℝ)..x,V t)=∑ j,E j/ρ j*(Real.exp (ρ j*x)-1)  := by sorry
