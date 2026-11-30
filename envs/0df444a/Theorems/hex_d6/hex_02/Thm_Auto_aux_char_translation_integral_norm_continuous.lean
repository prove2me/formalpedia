-- Prove2me | Theorems.hex_d6.hex_02.Thm_Auto_aux_char_translation_integral_norm_continuous
-- name    : Auto.aux_char_translation_integral_norm_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:16.109752+00:00
-- url     : https://prove2.me/theorems/d602b34b-746c-501c-8bfe-99800cde034a
-- title:
--   Auto: aux char translation integral norm continuous
-- statement:
--   The Auto construction uses the aux char translation integral norm continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L563-L597
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L563-L597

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

theorem Auto.aux_char_translation_integral_norm_continuous {f : ℝ → ℝ}
    (hf : Integrable f) :
    Continuous (fun p : ℝ => ∫ x : ℝ, ‖f (x - p) - f x‖) := by sorry
