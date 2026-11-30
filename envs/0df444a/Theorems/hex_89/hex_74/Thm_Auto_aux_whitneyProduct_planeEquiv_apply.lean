-- Prove2me | Theorems.hex_89.hex_74.Thm_Auto_aux_whitneyProduct_planeEquiv_apply
-- name    : Auto.aux_whitneyProduct_planeEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:20:45.240245+00:00
-- url     : https://prove2.me/theorems/89745683-0aed-565d-a019-6150343c3748
-- title:
--   Auto: aux whitney Product plane Equiv apply
-- statement:
--   The Auto construction uses the aux whitney Product plane Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5900-L5902
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5900-L5902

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

theorem Auto.aux_whitneyProduct_planeEquiv_apply (u : EuclideanSpace ℝ (Fin 2)) :
    aux_whitneyProduct_planeEquiv u = (u 0, u 1) := by sorry
