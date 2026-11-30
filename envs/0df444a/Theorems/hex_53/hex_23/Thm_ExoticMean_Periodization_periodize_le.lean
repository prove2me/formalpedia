-- Prove2me | Theorems.hex_53.hex_23.Thm_ExoticMean_Periodization_periodize_le
-- name    : ExoticMean.Periodization.periodize_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:10.250386+00:00
-- url     : https://prove2.me/theorems/5323ba56-6f71-5c39-9013-1e352363e828
-- title:
--   Periodization: periodize le
-- statement:
--   The Periodization construction uses the periodize le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L174-L179
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L174-L179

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

theorem ExoticMean.Periodization.periodize_le (f g : TestFunction)
    (hle : ∀ᵐ r ∂volume, f.val r ≤ g.val r) :
    ∀ᵐ r ∂volume, (periodize f).val r ≤ (periodize g).val r := by sorry
