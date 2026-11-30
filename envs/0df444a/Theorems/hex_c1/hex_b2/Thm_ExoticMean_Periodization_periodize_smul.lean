-- Prove2me | Theorems.hex_c1.hex_b2.Thm_ExoticMean_Periodization_periodize_smul
-- name    : ExoticMean.Periodization.periodize_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:14.774648+00:00
-- url     : https://prove2.me/theorems/c1b2d4d5-7f79-5a07-8a9e-18fd06609793
-- title:
--   Periodization: periodize smul
-- statement:
--   The Periodization construction uses the periodize smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L160-L172
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L160-L172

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

theorem ExoticMean.Periodization.periodize_smul (f g : TestFunction) (c : ℝ)
    (heq : f.val =ᵐ[volume] fun r => c * g.val r) :
    periodize f = c • periodize g := by sorry
