-- Prove2me | Theorems.hex_95.hex_67.Thm_Auto_aux_diagonalBand_prefix_bound
-- name    : Auto.aux_diagonalBand_prefix_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:19.764789+00:00
-- url     : https://prove2.me/theorems/9567a969-1cda-57f4-841e-b4fde59254ae
-- title:
--   Auto: aux diagonal Band prefix bound
-- statement:
--   The Auto construction uses the aux diagonal Band prefix bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1609-L1626
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1609-L1626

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

theorem Auto.aux_diagonalBand_prefix_bound {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (H : ℕ) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j y => ∑ h ∈ Finset.range (H + 1), aux_diagonalBandSequence D h j y) ≤
      ENNReal.ofReal C_diagonalBandReduction := by sorry
