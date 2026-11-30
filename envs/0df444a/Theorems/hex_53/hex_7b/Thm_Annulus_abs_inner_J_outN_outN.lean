-- Prove2me | Theorems.hex_53.hex_7b.Thm_Annulus_abs_inner_J_outN_outN
-- name    : Annulus.abs_inner_J_outN_outN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:12.3343+00:00
-- url     : https://prove2.me/theorems/537b7617-caaf-5010-8344-9e5e045d931a
-- title:
--   Annulus: abs inner J out N out N
-- statement:
--   The Annulus construction uses the abs inner J out N out N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L60-L62
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L60-L62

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

theorem Annulus.abs_inner_J_outN_outN (P : ι → Plank) (A : Finset ι) (k l : ι) :
    |inner ℝ (J (outN P A k)) (outN P A l)| = |inner ℝ (J (P k).n) (P l).n| := by sorry
