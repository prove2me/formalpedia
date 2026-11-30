-- Prove2me | Theorems.hex_96.hex_bb.Thm_Auto_aux_thetaPrimitive_tilde_integrable
-- name    : Auto.aux_thetaPrimitive_tilde_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:12:05.923046+00:00
-- url     : https://prove2.me/theorems/96bb3479-3750-5e51-ba63-5d84bf9129a5
-- title:
--   Auto: aux theta Primitive tilde integrable
-- statement:
--   The Auto construction uses the aux theta Primitive tilde integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3857-L3878
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3857-L3878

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

theorem Auto.aux_thetaPrimitive_tilde_integrable (b : windowBasedBumpFunctions) :
    Integrable (windowBasedBumpFunctions.thetaTilde b) := by sorry
