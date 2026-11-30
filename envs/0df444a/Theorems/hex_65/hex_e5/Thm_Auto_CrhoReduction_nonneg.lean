-- Prove2me | Theorems.hex_65.hex_e5.Thm_Auto_CrhoReduction_nonneg
-- name    : Auto.CrhoReduction_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:59.466639+00:00
-- url     : https://prove2.me/theorems/65e570b3-4a88-5c33-a748-01c32e3b62ef
-- title:
--   Auto: Crho Reduction nonneg
-- statement:
--   The Auto construction uses the Crho Reduction nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L502-L505
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L502-L505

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

theorem Auto.CrhoReduction_nonneg : 0 ≤ C_rhoKernelsReduction := by sorry
