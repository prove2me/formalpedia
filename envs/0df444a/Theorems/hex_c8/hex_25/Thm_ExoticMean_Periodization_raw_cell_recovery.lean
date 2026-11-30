-- Prove2me | Theorems.hex_c8.hex_25.Thm_ExoticMean_Periodization_raw_cell_recovery
-- name    : ExoticMean.Periodization.raw_cell_recovery
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:31.230974+00:00
-- url     : https://prove2.me/theorems/c8253202-3b58-59ac-a2b3-e59601f61de7
-- title:
--   Periodization: raw cell recovery
-- statement:
--   The Periodization construction uses the raw cell recovery property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L296-L307
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L296-L307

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

theorem ExoticMean.Periodization.raw_cell_recovery (f : ℝ → ℝ) (hf : Function.Periodic f 1) (r : ℝ) :
    raw ((Ioc (0 : ℝ) 1).indicator f) r = f r := by sorry
