-- Prove2me | Theorems.hex_8e.hex_5a.Thm_Annulus_volume_eq_frame_preimage
-- name    : Annulus.volume_eq_frame_preimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:30.817795+00:00
-- url     : https://prove2.me/theorems/8e5a4212-4740-5b3f-ba0a-5cf6a915693d
-- title:
--   Annulus: volume eq frame preimage
-- statement:
--   The Annulus construction uses the volume eq frame preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L180-L181
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L180-L181

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.volume_eq_frame_preimage (c e : Plane) (he : ‖e‖ = 1) (S : Set Plane) :
    volume S = volume (frame c e ⁻¹' S) := by sorry
