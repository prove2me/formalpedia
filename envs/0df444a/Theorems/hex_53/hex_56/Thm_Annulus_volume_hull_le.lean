-- Prove2me | Theorems.hex_53.hex_56.Thm_Annulus_volume_hull_le
-- name    : Annulus.volume_hull_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:31.788815+00:00
-- url     : https://prove2.me/theorems/5356f753-34ed-5062-95b4-5f840aa741bc
-- title:
--   Annulus: volume hull le
-- statement:
--   `|K₀| ≤ 8 ρ² sin β`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L166-L172
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L166-L172

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.volume_hull_le {P Q : Plank} {c : Plane} (hcP : c ∈ chord P) (hcQ : c ∈ chord Q) :
    volume (hull P Q) ≤ ENNReal.ofReal (8 * kRho ^ 2 * |inner ℝ (J P.n) Q.n|) := by sorry
