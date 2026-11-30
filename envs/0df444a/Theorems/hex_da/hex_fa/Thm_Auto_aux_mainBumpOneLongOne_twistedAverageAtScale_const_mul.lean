-- Prove2me | Theorems.hex_da.hex_fa.Thm_Auto_aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul
-- name    : Auto.aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:27:44.820922+00:00
-- url     : https://prove2.me/theorems/dafa1f09-d8c6-5a0f-9f61-7cd0b9b0f00e
-- title:
--   Auto: aux main Bump One Long One twisted Average At Scale const mul
-- statement:
--   The Auto construction uses the aux main Bump One Long One twisted Average At Scale const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2116-L2132
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2116-L2132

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

theorem Auto.aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul {n : ℕ} (c : ℝ)
    (phi : ℝ → ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) :
    twistedAverageAtScale s (fun u => c * phi u) f =
      fun x => c * twistedAverageAtScale s phi f x := by sorry
