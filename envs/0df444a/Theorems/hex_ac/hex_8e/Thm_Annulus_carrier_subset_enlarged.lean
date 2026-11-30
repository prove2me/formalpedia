-- Prove2me | Theorems.hex_ac.hex_8e.Thm_Annulus_carrier_subset_enlarged
-- name    : Annulus.carrier_subset_enlarged
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:20.740312+00:00
-- url     : https://prove2.me/theorems/ac8e7594-9006-5902-a0db-a6c01d4aa038
-- title:
--   Annulus: carrier subset enlarged
-- statement:
--   The Annulus construction uses the carrier subset enlarged property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L73-L79
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean#L73-L79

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

theorem Annulus.carrier_subset_enlarged (Q : Plank) {w : ℝ} (hw : 0 < w) :
    Q.carrier ⊆ enlarged Q w := by sorry
