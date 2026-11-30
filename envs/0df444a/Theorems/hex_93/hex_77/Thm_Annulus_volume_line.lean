-- Prove2me | Theorems.hex_93.hex_77.Thm_Annulus_volume_line
-- name    : Annulus.volume_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:23.238132+00:00
-- url     : https://prove2.me/theorems/9377331e-b8f6-533c-9aaa-053365cd0074
-- title:
--   Annulus: volume line
-- statement:
--   The Annulus construction uses the volume line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L24-L41
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L24-L41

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

theorem Annulus.volume_line (n : Plane) (hn : ‖n‖ = 1) (c : ℝ) : volume {x : Plane | inner ℝ x n = c} = 0 := by sorry
