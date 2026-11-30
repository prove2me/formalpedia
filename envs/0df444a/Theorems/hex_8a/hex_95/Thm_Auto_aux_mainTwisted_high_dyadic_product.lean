-- Prove2me | Theorems.hex_8a.hex_95.Thm_Auto_aux_mainTwisted_high_dyadic_product
-- name    : Auto.aux_mainTwisted_high_dyadic_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:24.571629+00:00
-- url     : https://prove2.me/theorems/8a95c338-508a-5c8c-bee9-4fcd58f82c7d
-- title:
--   Auto: aux main Twisted high dyadic product
-- statement:
--   The Auto construction uses the aux main Twisted high dyadic product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12310-L12319
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12310-L12319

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
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real

theorem Auto.aux_mainTwisted_high_dyadic_product (q : ℕ) :
    ((2 : ℝ) ^ q) * (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ)) =
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ q := by sorry
