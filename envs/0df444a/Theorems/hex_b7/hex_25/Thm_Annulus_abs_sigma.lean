-- Prove2me | Theorems.hex_b7.hex_25.Thm_Annulus_abs_sigma
-- name    : Annulus.abs_sigma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:02.373399+00:00
-- url     : https://prove2.me/theorems/b72599d9-6579-5700-abcc-7a243d80a13c
-- title:
--   Annulus: abs sigma
-- statement:
--   The Annulus construction uses the abs sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L31-L32
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L31-L32

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.abs_sigma {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by sorry
