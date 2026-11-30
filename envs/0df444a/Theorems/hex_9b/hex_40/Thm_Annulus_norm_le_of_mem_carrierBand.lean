-- Prove2me | Theorems.hex_9b.hex_40.Thm_Annulus_norm_le_of_mem_carrierBand
-- name    : Annulus.norm_le_of_mem_carrierBand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:24.0388+00:00
-- url     : https://prove2.me/theorems/9b404eff-7919-52cf-bea7-bac4754c5888
-- title:
--   Annulus: norm le of mem carrier Band
-- statement:
--   The Annulus construction uses the norm le of mem carrier Band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L40-L55
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L40-L55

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

theorem Annulus.norm_le_of_mem_carrierBand {Q : Plank} {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hQ : |Q.mid| ≤ 7 / 100 * kRho) (hh : h ≤ 7 / 100 * kRho) {x : Plane}
    (hx : x ∈ carrierBand Q σ h) : ‖x‖ ≤ 62 / 100 * kRho := by sorry
