-- Prove2me | Theorems.hex_7a.hex_71.Thm_Auto_aux_diagonalBand_target_mem
-- name    : Auto.aux_diagonalBand_target_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:43.880129+00:00
-- url     : https://prove2.me/theorems/7a7143ed-63cd-4bef-bf04-16f1a53d8db8
-- title:
--   Auto: aux diagonal Band target mem
-- statement:
--   The Auto construction uses the aux diagonal Band target mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1596-L1599
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1596-L1599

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

theorem Auto.aux_diagonalBand_target_mem (D : ReductionData) :
    MemKernelSequence 1 (fun j => aux_liftPlaneKernel (D.kernel j)) := by sorry
