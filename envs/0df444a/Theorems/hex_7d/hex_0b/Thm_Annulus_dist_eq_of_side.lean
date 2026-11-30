-- Prove2me | Theorems.hex_7d.hex_0b.Thm_Annulus_dist_eq_of_side
-- name    : Annulus.dist_eq_of_side
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:08.845941+00:00
-- url     : https://prove2.me/theorems/7d0bc2a2-a4ba-5f33-85e5-6056496f054a
-- title:
--   Annulus: dist eq of side
-- statement:
--   The Annulus construction uses the dist eq of side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L45-L54
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L45-L54

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_60.hex_5e.Def_PlanksLean_Overlap_Needle
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*}

theorem Annulus.dist_eq_of_side (P : ι → Plank) (A : Finset ι) (k : ι) {x : Plane}
    (hx : inner ℝ x (outN P A k) < outC P A k) :
    |inner ℝ x (P k).n - (P k).mid| = (P k).width / 2 + (outC P A k - inner ℝ x (outN P A k)) := by sorry
