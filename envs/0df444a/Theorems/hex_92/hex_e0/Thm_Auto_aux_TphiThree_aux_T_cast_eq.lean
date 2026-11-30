-- Prove2me | Theorems.hex_92.hex_e0.Thm_Auto_aux_TphiThree_aux_T_cast_eq
-- name    : Auto.aux_TphiThree_aux_T_cast_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:21.057603+00:00
-- url     : https://prove2.me/theorems/92e0f73c-eeb5-53ce-8140-18f349a42c38
-- title:
--   Auto: aux Tphi Three aux T cast eq
-- statement:
--   The Auto construction uses the aux Tphi Three aux T cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3465-L3481
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3465-L3481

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

theorem Auto.aux_TphiThree_aux_T_cast_eq (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (fun x : ℝ ↦ (aux_sd_T f x : ℂ)) =
      Auto.aux_T (fun x : ℝ ↦ (f x : ℂ)) := by sorry
