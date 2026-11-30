-- Prove2me | Theorems.hex_81.hex_48.Thm_Annulus_inner_decomp
-- name    : Annulus.inner_decomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:45.702345+00:00
-- url     : https://prove2.me/theorems/81482ab3-35c3-5418-973d-c7268afcee72
-- title:
--   Annulus: inner decomp
-- statement:
--   Decomposition of an inner product in the frame `(n, Jn)`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L26-L29
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L26-L29

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.inner_decomp {n : Plane} (hn : ‖n‖ = 1) (x q : Plane) :
    inner ℝ x q = inner ℝ x n * inner ℝ n q + inner ℝ x (J n) * inner ℝ (J n) q := by sorry
