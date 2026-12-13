-- Prove2me | Theorems.hex_72.hex_cf.Thm_RefractedLevy2010_Bridges_hazardPrimitiveRegularity
-- name    : RefractedLevy2010.Bridges.hazardPrimitiveRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:04:59.363878+00:00
-- url     : https://prove2.me/theorems/72cf5f2c-e2d8-5459-ab09-978747f96433
-- title:
--   Absolute continuity and derivative of the classical hazard primitive
-- statement:
--   Absolute continuity and derivative of the classical hazard primitive.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.hazardPrimitiveRegularity (W : ℝ → ℝ) (q a k b : ℝ) (hb : 0≤b)
    (hW : Monotone W) (hC : ContinuousOn W (Ici 0))
    (hAC : ∀ t≥b,AbsolutelyContinuousOnInterval W b t)
    (hkAC : k≠0 → ∀ t≥b,AbsolutelyContinuousOnInterval (deriv W) b t)
    (hkD : k≠0 → ∀ t>0,DifferentiableAt ℝ (deriv W) t) :
    let F (x : ℝ) := Z W q x-a*W x-k*deriv W x
    (∀ t≥b,AbsolutelyContinuousOnInterval F b t) ∧
    (deriv F =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun z => q*W z-a*deriv W z-k*iteratedDeriv 2 W z)  := by sorry
