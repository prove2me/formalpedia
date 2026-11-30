-- Prove2me | Theorems.hex_9f.hex_3f.Thm_Auto_aux_leftBumpOneShort_prismForm_const_mul
-- name    : Auto.aux_leftBumpOneShort_prismForm_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:18.383333+00:00
-- url     : https://prove2.me/theorems/9f3f3d69-c629-4ee4-874e-e462b00b693b
-- title:
--   Auto: aux left Bump One Short prism Form const mul
-- statement:
--   The Auto construction uses the aux left Bump One Short prism Form const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6587-L6616
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6587-L6616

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

theorem Auto.aux_leftBumpOneShort_prismForm_const_mul
    {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (M : MKernel 1)
    (F : Fin n → RealVector n → ℝ) :
    prismForm n 1 (by omega) hn (fun y => c * M y) F =
      c * prismForm n 1 (by omega) hn M F := by sorry
