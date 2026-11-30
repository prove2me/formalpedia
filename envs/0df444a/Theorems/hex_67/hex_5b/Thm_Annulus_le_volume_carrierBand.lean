-- Prove2me | Theorems.hex_67.hex_5b.Thm_Annulus_le_volume_carrierBand
-- name    : Annulus.le_volume_carrierBand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:28.746204+00:00
-- url     : https://prove2.me/theorems/675b35cd-7ef1-552d-ad52-321b97a9a199
-- title:
--   Annulus: le volume carrier Band
-- statement:
--   Lower bound for the area of a carrier band.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L66-L91
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L66-L91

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

theorem Annulus.le_volume_carrierBand (Q : Plank) {σ h : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ENNReal.ofReal (6 / 5 * kRho * h) ≤ volume (carrierBand Q σ h) := by sorry
