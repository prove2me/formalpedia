-- Prove2me | Theorems.hex_b1.hex_c4.Thm_Auto_constantNonWhitneySkipReduction
-- name    : Auto.constantNonWhitneySkipReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:01.528245+00:00
-- url     : https://prove2.me/theorems/b1c452f3-c4bb-548a-aac2-c8bf4e87a7e1
-- title:
--   Auto: constant Non Whitney Skip Reduction
-- statement:
--   **Lemma (constant $C_{\text{induct positive terms - reduction variant, non-Whitney, skip
--   terms}}$).**
--
--   $$
--   C_{\text{induct positive terms - reduction variant, non-Whitney, skip terms}}
--   <\tfrac89 2^{542}<2^{542}.
--   $$
--
--   See also `Auto.inductPositiveTermsReductionNonWhitneySkip`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3694-L3727
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3694-L3727

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.constantNonWhitneySkipReduction {n : ℕ} (_hn : 2 ≤ n) :
    C_inductPositiveTermsReductionNonWhitneySkip n <
      (8 / 9 : ℝ) * (2 : ℝ) ^ 542 := by sorry
