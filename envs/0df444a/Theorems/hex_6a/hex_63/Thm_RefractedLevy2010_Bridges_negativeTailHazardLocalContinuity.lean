-- Prove2me | Theorems.hex_6a.hex_63.Thm_RefractedLevy2010_Bridges_negativeTailHazardLocalContinuity
-- name    : RefractedLevy2010.Bridges.negativeTailHazardLocalContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:41:15.966887+00:00
-- url     : https://prove2.me/theorems/6a6322b3-e0a4-5931-ae38-ab6a8aabd46b
-- title:
--   The renormalized negative jump hazard is continuous at every positive reserve
-- statement:
--   The renormalized negative jump hazard is continuous at every positive reserve.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.negativeTailHazardLocalContinuity (W A : ℝ → ℝ) (r : ℝ) (hr : 0<r)
    (hmW : Measurable W) (hmA : Measurable A)
    (hnW : ∀ x,0≤W x) (hnA : ∀ y,0≤A y) (hW0 : ∀ x<0,W x=0)
    (hMon : Monotone W) (hc : ContinuousOn W (Ioi 0))
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a b))
    (hA : IntegrableOn (fun y => (Real.exp (-r*y)-Real.exp (-(r+1)*y))*A y) (Ioi 0)) :
    let F (x y : ℝ) := (Real.exp (-r*y)*W x-W (x-y))*A y
    (∀ x>0,IntegrableOn (F x) (Ioi 0)) ∧
      ContinuousOn (fun x => ∫ y in Ioi (0:ℝ),F x y) (Ioi 0)  := by sorry
