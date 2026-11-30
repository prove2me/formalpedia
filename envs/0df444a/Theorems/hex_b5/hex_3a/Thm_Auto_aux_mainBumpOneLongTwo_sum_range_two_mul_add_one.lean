-- Prove2me | Theorems.hex_b5.hex_3a.Thm_Auto_aux_mainBumpOneLongTwo_sum_range_two_mul_add_one
-- name    : Auto.aux_mainBumpOneLongTwo_sum_range_two_mul_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:04:28.04228+00:00
-- url     : https://prove2.me/theorems/b53a076a-d9e2-5e8d-82ea-510a0c331901
-- title:
--   Auto: aux main Bump One Long Two sum range two mul add one
-- statement:
--   The Auto construction uses the aux main Bump One Long Two sum range two mul add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2423-L2430
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L2423-L2430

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

theorem Auto.aux_mainBumpOneLongTwo_sum_range_two_mul_add_one
    {M : Type*} [AddCommMonoid M] (q : ℕ → M) (K : ℕ) :
    (∑ j ∈ Finset.range (2 * K + 1), q j) =
      (∑ j ∈ Finset.range (K + 1), q (2 * j)) +
        ∑ j ∈ Finset.range K, q (2 * j + 1) := by sorry
