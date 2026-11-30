-- Prove2me | Theorems.hex_bf.hex_a4.Thm_Auto_aux_leftBumpOneShort_whitneySequence_form_nonneg
-- name    : Auto.aux_leftBumpOneShort_whitneySequence_form_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:10:05.197359+00:00
-- url     : https://prove2.me/theorems/bfa4eca0-17bc-54f6-8ccc-317961bfd5bd
-- title:
--   Auto: aux left Bump One Short whitney Sequence form nonneg
-- statement:
--   The Auto construction uses the aux left Bump One Short whitney Sequence form nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6735-L6745
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6735-L6745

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

theorem Auto.aux_leftBumpOneShort_whitneySequence_form_nonneg
    {n : ℕ} (hn : 1 ≤ n) (Psi : WhitneyKernelData)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (j : ℤ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    0 ≤ prismForm n 1 (by omega) hn (aux_whitneySequence Psi.kernel a j)
      (fun i x => F i x) := by sorry
