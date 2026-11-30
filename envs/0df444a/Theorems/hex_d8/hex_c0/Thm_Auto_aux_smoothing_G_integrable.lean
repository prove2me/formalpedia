-- Prove2me | Theorems.hex_d8.hex_c0.Thm_Auto_aux_smoothing_G_integrable
-- name    : Auto.aux_smoothing_G_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:12:05.788718+00:00
-- url     : https://prove2.me/theorems/d8c08d41-8aa1-54c7-8dc6-31417796ba77
-- title:
--   Auto: aux smoothing G integrable
-- statement:
--   The Auto construction uses the aux smoothing G integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1351-L1359
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1351-L1359

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_smoothing_G_integrable (b : windowBasedBumpFunctions) :
    Integrable (aux_smoothing_G b) := by sorry
