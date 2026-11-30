-- Prove2me | Theorems.hex_94.hex_61.Thm_Annulus_overlap_theorem
-- name    : Annulus.overlap_theorem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:06.229243+00:00
-- url     : https://prove2.me/theorems/9461e426-dafe-53f1-8e19-a1adf07197a0
-- title:
--   Annulus: overlap theorem
-- statement:
--   Theorem 2.1 (quantitative overlap theorem): there are constants `c > 0` and
--   `r_ov > 0` such that `I(𝒫) ≥ (c/r)|H(𝒫)|` whenever `H(𝒫) ⊆ rD` with `0 < r < r_ov`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Main.lean#L22-L23
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Main.lean#L22-L23

module
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
noncomputable section
open Annulus

theorem Annulus.overlap_theorem : ∃ c > 0, OverlapTheoremWith c := by sorry
