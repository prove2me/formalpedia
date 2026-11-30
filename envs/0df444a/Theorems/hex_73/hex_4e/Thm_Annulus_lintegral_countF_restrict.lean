-- Prove2me | Theorems.hex_73.hex_4e.Thm_Annulus_lintegral_countF_restrict
-- name    : Annulus.lintegral_countF_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:47.437707+00:00
-- url     : https://prove2.me/theorems/734e2f07-b0ac-54e2-9a17-e23c3a7a313a
-- title:
--   Annulus: lintegral count F restrict
-- statement:
--   The Annulus construction uses the lintegral count F restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L35-L41
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L35-L41

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.lintegral_countF_restrict (P : ι → Plank) (B : Set Plane) :
    ∫⁻ x in B, (countF P x : ℝ≥0∞) = ∑ i, volume ((P i).carrier ∩ B) := by sorry
