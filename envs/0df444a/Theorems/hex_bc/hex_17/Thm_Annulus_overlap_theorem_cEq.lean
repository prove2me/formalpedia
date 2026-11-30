-- Prove2me | Theorems.hex_bc.hex_17.Thm_Annulus_overlap_theorem_cEq
-- name    : Annulus.overlap_theorem_cEq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:16:06.706232+00:00
-- url     : https://prove2.me/theorems/bc17871a-593e-403c-aa2a-d92d8503d237
-- title:
--   Annulus: overlap theorem c Eq
-- statement:
--   Theorem 2.1 (quantitative overlap theorem), with the constant `cEq`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L351-L355
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L351-L355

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

theorem Annulus.overlap_theorem_cEq : OverlapTheoremWith cEq := by sorry
