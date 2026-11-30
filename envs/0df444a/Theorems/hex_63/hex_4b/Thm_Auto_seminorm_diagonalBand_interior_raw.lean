-- Prove2me | Theorems.hex_63.hex_4b.Thm_Auto_seminorm_diagonalBand_interior_raw
-- name    : Auto.seminorm_diagonalBand_interior_raw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:19.646266+00:00
-- url     : https://prove2.me/theorems/634ba323-7b90-5cc3-abe9-2a242cb1af4d
-- title:
--   Auto: seminorm diagonal Band interior raw
-- statement:
--   The Auto construction uses the seminorm diagonal Band interior raw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L626-L682
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L626-L682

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

theorem Auto.seminorm_diagonalBand_interior_raw {n : ℕ} (hn : 2 < n)
    (D : ReductionData) (h : ℕ) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_diagonalBandSequence D h) ≤
      ENNReal.ofReal (Real.sqrt C_nReduction *
        Real.sqrt (C_increaseDataReduction * Real.rpow 2 (-(h : ℝ) / 4))) := by sorry
