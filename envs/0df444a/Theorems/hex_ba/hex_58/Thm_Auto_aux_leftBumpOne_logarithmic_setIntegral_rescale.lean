-- Prove2me | Theorems.hex_ba.hex_58.Thm_Auto_aux_leftBumpOne_logarithmic_setIntegral_rescale
-- name    : Auto.aux_leftBumpOne_logarithmic_setIntegral_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:20.506878+00:00
-- url     : https://prove2.me/theorems/ba58767f-3d1b-545a-82ac-aea631b30aa5
-- title:
--   Auto: aux left Bump One logarithmic set Integral rescale
-- statement:
--   Lemma `Auto.leftBumpOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9464-L9493
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9464-L9493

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

theorem Auto.aux_leftBumpOne_logarithmic_setIntegral_rescale (a : ℝ) (ha : 0 < a)
    (g : ℝ → ℝ) :
    (∫ t : ℝ in Set.Icc a (a * 2), |g t| ^ 2 * t⁻¹) =
      ∫ t : ℝ in Set.Icc 1 2, |g (a * t)| ^ 2 * t⁻¹ := by sorry
