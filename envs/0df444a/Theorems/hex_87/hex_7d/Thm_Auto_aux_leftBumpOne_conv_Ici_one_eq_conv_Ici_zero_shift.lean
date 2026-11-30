-- Prove2me | Theorems.hex_87.hex_7d.Thm_Auto_aux_leftBumpOne_conv_Ici_one_eq_conv_Ici_zero_shift
-- name    : Auto.aux_leftBumpOne_conv_Ici_one_eq_conv_Ici_zero_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:22.882506+00:00
-- url     : https://prove2.me/theorems/877d5b3a-bf1b-596d-8650-61e86cb60f3c
-- title:
--   Auto: aux left Bump One conv Ici one eq conv Ici zero shift
-- statement:
--   The Auto construction uses the aux left Bump One conv Ici one eq conv Ici zero shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10973-L11003
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10973-L11003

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

theorem Auto.aux_leftBumpOne_conv_Ici_one_eq_conv_Ici_zero_shift (g : ℝ → ℝ) (x : ℝ) :
    Auto.aux_realConvolution
      (Auto.aux_indicator (Set.Ici 1)) g x =
      Auto.aux_realConvolution
        (Auto.aux_indicator (Set.Ici 0)) g (x - 1) := by sorry
