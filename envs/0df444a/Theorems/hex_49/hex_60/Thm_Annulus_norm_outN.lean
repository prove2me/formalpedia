-- Prove2me | Theorems.hex_49.hex_60.Thm_Annulus_norm_outN
-- name    : Annulus.norm_outN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:04.988371+00:00
-- url     : https://prove2.me/theorems/496047e3-cc29-587f-ae89-26592aa59732
-- title:
--   Annulus: norm out N
-- statement:
--   The Annulus construction uses the norm out N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L34-L35
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Needle.lean#L34-L35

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

theorem Annulus.norm_outN (P : ι → Plank) (A : Finset ι) (k : ι) : ‖outN P A k‖ = 1 := by sorry
