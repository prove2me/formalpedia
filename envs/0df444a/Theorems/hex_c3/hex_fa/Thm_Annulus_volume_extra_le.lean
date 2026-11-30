-- Prove2me | Theorems.hex_c3.hex_fa.Thm_Annulus_volume_extra_le
-- name    : Annulus.volume_extra_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:37.541135+00:00
-- url     : https://prove2.me/theorems/c3fab0c7-2a5c-5619-b308-35ff243ad06b
-- title:
--   Annulus: volume extra le
-- statement:
--   The extra region `Q' \ Q` meets the unit disk in area at most `2w`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L136-L157
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L136-L157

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

theorem Annulus.volume_extra_le (Q : Plank) {w : ℝ} (hw : 0 < w) :
    volume ((enlarged Q w \ Q.carrier) ∩ unitDisk) ≤ ENNReal.ofReal (2 * w) := by sorry
