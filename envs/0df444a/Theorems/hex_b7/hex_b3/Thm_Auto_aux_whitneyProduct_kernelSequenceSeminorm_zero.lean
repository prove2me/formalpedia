-- Prove2me | Theorems.hex_b7.hex_b3.Thm_Auto_aux_whitneyProduct_kernelSequenceSeminorm_zero
-- name    : Auto.aux_whitneyProduct_kernelSequenceSeminorm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:47.184008+00:00
-- url     : https://prove2.me/theorems/b7b38d3e-7de2-56eb-bde1-0d797bbd99e8
-- title:
--   Auto: aux whitney Product kernel Sequence Seminorm zero
-- statement:
--   The Auto construction uses the aux whitney Product kernel Sequence Seminorm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6546-L6550
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L6546-L6550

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

theorem Auto.aux_whitneyProduct_kernelSequenceSeminorm_zero {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    kernelSequenceSeminorm n k hk hkn (0 : KernelSequence k) = 0 := by sorry
