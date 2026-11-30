-- Prove2me | Theorems.hex_61.hex_72.Thm_Annulus_volume_denseRegion_le
-- name    : Annulus.volume_denseRegion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:34.701546+00:00
-- url     : https://prove2.me/theorems/6172fdbd-0f2f-5dec-922a-8c54688ad7e3
-- title:
--   Annulus: volume dense Region le
-- statement:
--   `δ |U_δ| ≤ 25 I(𝒫)`, from the Vitali `5r`-covering lemma.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Vitali.lean#L51-L100
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Vitali.lean#L51-L100

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.volume_denseRegion_le (P : ι → Plank) (δ : ℝ) :
    ENNReal.ofReal δ * volume (denseRegion P δ) ≤ 25 * excessF P := by sorry
