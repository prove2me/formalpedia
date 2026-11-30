-- Prove2me | Theorems.hex_54.hex_0e.Thm_Auto_aux_leftBumpOneShort_whitneySequence_memW0
-- name    : Auto.aux_leftBumpOneShort_whitneySequence_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:11.940194+00:00
-- url     : https://prove2.me/theorems/540e8403-6274-5f4f-995a-3d2fb7e6c157
-- title:
--   Auto: aux left Bump One Short whitney Sequence mem W0
-- statement:
--   The Auto construction uses the aux left Bump One Short whitney Sequence mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6671-L6677
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6671-L6677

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

theorem Auto.aux_leftBumpOneShort_whitneySequence_memW0
    (Psi : WhitneyKernelData) (a : ℤ → ℝ) (ha : SpacedSequence a) :
    ∀ j : ℤ, MemW0 (aux_whitneySequence Psi.kernel a j) := by sorry
