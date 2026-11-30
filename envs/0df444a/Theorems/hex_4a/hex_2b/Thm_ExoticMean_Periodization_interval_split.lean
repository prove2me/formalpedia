-- Prove2me | Theorems.hex_4a.hex_2b.Thm_ExoticMean_Periodization_interval_split
-- name    : ExoticMean.Periodization.interval_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:25.363238+00:00
-- url     : https://prove2.me/theorems/4a2b0c03-8742-5334-bd90-3572bd91d84d
-- title:
--   Periodization: interval split
-- statement:
--   The Periodization construction uses the interval split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L266-L275
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L266-L275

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

theorem ExoticMean.Periodization.interval_split (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (interval a c 1).val =ᵐ[volume]
      fun r => (interval a b 1).val r + (interval b c 1).val r := by sorry
