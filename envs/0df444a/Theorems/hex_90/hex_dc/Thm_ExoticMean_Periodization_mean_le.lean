-- Prove2me | Theorems.hex_90.hex_dc.Thm_ExoticMean_Periodization_mean_le
-- name    : ExoticMean.Periodization.mean_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:17.510431+00:00
-- url     : https://prove2.me/theorems/90dc3f4f-d748-542c-8a3f-3a7318c6c37f
-- title:
--   Periodization: mean le
-- statement:
--   The Periodization construction uses the mean le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L181-L191
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L181-L191

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization

theorem ExoticMean.Periodization.mean_le (m : LinftyPer →L[ℝ] ℝ) (hpos : Positive m.toLinearMap)
    (f g : TestFunction) (hle : ∀ᵐ r ∂volume, f.val r ≤ g.val r) :
    m (periodize f) ≤ m (periodize g) := by sorry
