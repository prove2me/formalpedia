-- Prove2me | Theorems.hex_a0.hex_4f.Thm_Auto_aux_char_translation_integral_norm_tendsto
-- name    : Auto.aux_char_translation_integral_norm_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:02:50.336912+00:00
-- url     : https://prove2.me/theorems/a04fa67a-2ecf-4207-90b0-7f58d85f1dd2
-- title:
--   Auto: aux char translation integral norm tendsto
-- statement:
--   The Auto construction uses the aux char translation integral norm tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L599-L602
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L599-L602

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

theorem Auto.aux_char_translation_integral_norm_tendsto {f : ℝ → ℝ}
    (hf : Integrable f) :
    Tendsto (fun p : ℝ => ∫ x : ℝ, ‖f (x - p) - f x‖) (nhds 0) (nhds 0) := by sorry
