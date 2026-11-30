-- Prove2me | Theorems.hex_b7.hex_37.Thm_Auto_aux_mainAuxOne_normalizer_mul_variation
-- name    : Auto.aux_mainAuxOne_normalizer_mul_variation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:07.366996+00:00
-- url     : https://prove2.me/theorems/b737b4e8-94bc-561c-8881-90876493f2c6
-- title:
--   Auto: aux main Aux One normalizer mul variation
-- statement:
--   The Auto construction uses the aux main Aux One normalizer mul variation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L382-L417
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L382-L417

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

theorem Auto.aux_mainAuxOne_normalizer_mul_variation (n : ℕ) (hn : 2 ≤ n)
    (J : ℕ) (hJ : 0 < J) :
    ENNReal.ofReal (min 1
      (Real.rpow (J : ℝ) (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)))) *
      ENNReal.ofReal ((J : ℝ) ^ variationExponent n) = 1 := by sorry
