-- Prove2me | Theorems.hex_a2.hex_2e.Thm_Annulus_removable_pays
-- name    : Annulus.removable_pays
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:23.149624+00:00
-- url     : https://prove2.me/theorems/a22ea2c1-4643-587d-8c89-36e8c802478f
-- title:
--   Annulus: removable pays
-- statement:
--   Proposition 5.1: a removable pair pays a fixed amount of dense area.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Dense.lean#L64-L229
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Dense.lean#L64-L229

module
public import Definitions.hex_35.hex_3d.Def_PlanksLean_Overlap_Arm
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 2000000

theorem Annulus.removable_pays (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hwρ : w ≤ kRho / 100)
    (hw : EqualWidth P w) {i j : ι} (hrem : IsRemovable P i j)
    (hsep : kA * w ≤ kRho * (P i).ang (P j)) :
    ENNReal.ofReal (kGamma * kRho * w) ≤
      volume (denseRegion P kDelta ∩ ((P i).carrier ∪ (P j).carrier) ∩
        closedBall 0 (5 * kRho)) := by sorry
