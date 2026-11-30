-- Prove2me | Theorems.hex_ae.hex_c8.Thm_Annulus_frame_inner_Je
-- name    : Annulus.frame_inner_Je
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:58.962625+00:00
-- url     : https://prove2.me/theorems/aec880c9-854d-5410-939f-7793dcc1d457
-- title:
--   Annulus: frame inner Je
-- statement:
--   The Annulus construction uses the frame inner Je property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L114-L120
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L114-L120

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.frame_inner_Je {c e : Plane} (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    inner ℝ (frame c e p - c) (J e) = p.2 := by sorry
