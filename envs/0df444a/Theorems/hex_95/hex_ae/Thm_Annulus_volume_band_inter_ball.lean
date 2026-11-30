-- Prove2me | Theorems.hex_95.hex_ae.Thm_Annulus_volume_band_inter_ball
-- name    : Annulus.volume_band_inter_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:58.370069+00:00
-- url     : https://prove2.me/theorems/95aeb1bc-56fc-4474-917c-08e86e84640e
-- title:
--   Annulus: volume band inter ball
-- statement:
--   A band of width `w/2` whose edge passes within `s ≥ 2w` of `z` meets `B(z, 2s)` in area at
--   least `3ws/2`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L134-L160
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L134-L160

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.volume_band_inter_ball {w s : ℝ} (hw0 : 0 < w) (hs : 2 * w ≤ s) {z ν : Plane}
    (hν : ‖ν‖ = 1) {o : ℝ} {S : Set Plane}
    (hband : ∀ x : Plane, o ≤ inner ℝ x ν → inner ℝ x ν ≤ o + w / 2 → x ∈ S)
    (hzo : |inner ℝ z ν - o| ≤ s) :
    ENNReal.ofReal (3 / 2 * w * s) ≤ volume (S ∩ ball z (2 * s)) := by sorry
