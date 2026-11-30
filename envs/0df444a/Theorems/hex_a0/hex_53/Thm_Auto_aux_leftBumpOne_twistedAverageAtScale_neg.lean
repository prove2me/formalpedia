-- Prove2me | Theorems.hex_a0.hex_53.Thm_Auto_aux_leftBumpOne_twistedAverageAtScale_neg
-- name    : Auto.aux_leftBumpOne_twistedAverageAtScale_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:12.624472+00:00
-- url     : https://prove2.me/theorems/a053bd58-56d5-5f13-8517-7b974df68ffb
-- title:
--   Auto: aux left Bump One twisted Average At Scale neg
-- statement:
--   The Auto construction uses the aux left Bump One twisted Average At Scale neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10920-L10933
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10920-L10933

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOne_twistedAverageAtScale_neg {n : ℕ}
    (phi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (t : ℝ) :
    twistedAverageAtScale t (-phi) (fun i y ↦ f i y) =
      -twistedAverageAtScale t phi (fun i y ↦ f i y) := by sorry
