-- Prove2me | Theorems.hex_cb.hex_16.Thm_Annulus_arm_pays
-- name    : Annulus.arm_pays
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:17.826043+00:00
-- url     : https://prove2.me/theorems/cb16d7a0-d3a7-5a65-aa6a-fda44ff42ce8
-- title:
--   Annulus: arm pays
-- statement:
--   Dense area along one arm (step 5 of the price estimate).
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Arm.lean#L28-L204
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Arm.lean#L28-L204

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Definitions.hex_20.hex_f7.Def_PlanksLean_Overlap_OneDim
public import Definitions.hex_35.hex_3d.Def_PlanksLean_Overlap_Arm
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1000000

theorem Annulus.arm_pays (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    {S : ι} (hSmid : |(P S).mid| ≤ kRho) (T : Finset ι) (hST : S ∉ T)
    (p ν : ι → Plane) (o : ι → ℝ) (hp : ∀ k ∈ T, p k ∈ chord (P S))
    (hν : ∀ k ∈ T, ‖ν k‖ = 1) (hpo : ∀ k ∈ T, inner ℝ (p k) (ν k) = o k)
    (hband : ∀ k ∈ T, ∀ x : Plane, o k ≤ inner ℝ x (ν k) → inner ℝ x (ν k) ≤ o k + w / 2 →
      x ∈ (P k).carrier)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hsin : ∀ k ∈ T, |inner ℝ (J (P S).n) (ν k)| ≤ a)
    (hC : 2 * w ≤ a * kRho) :
    ENNReal.ofReal (w / 2 * min (T.card * w / (192 * a)) (2 * kRho / 3)) ≤
      volume (denseRegion P kDelta ∩ (P S).carrier ∩ closedBall 0 (5 * kRho)) := by sorry
