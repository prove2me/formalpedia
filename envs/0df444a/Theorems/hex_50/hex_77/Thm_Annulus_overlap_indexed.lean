-- Prove2me | Theorems.hex_50.hex_77.Thm_Annulus_overlap_indexed
-- name    : Annulus.overlap_indexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:15:15.568976+00:00
-- url     : https://prove2.me/theorems/507705e6-d8bf-50ce-a793-a16371caa2c4
-- title:
--   Annulus: overlap indexed
-- statement:
--   Theorem 2.1 for indexed families.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L307-L346
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L307-L346

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.overlap_indexed (P : ι → Plank) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ kRho / 2000)
    (hH : holeF P ⊆ closedBall 0 r) :
    ENNReal.ofReal (cEq / r) * volume (holeF P) ≤ excessF P := by sorry
