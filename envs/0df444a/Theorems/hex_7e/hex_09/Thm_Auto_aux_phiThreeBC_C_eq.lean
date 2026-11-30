-- Prove2me | Theorems.hex_7e.hex_09.Thm_Auto_aux_phiThreeBC_C_eq
-- name    : Auto.aux_phiThreeBC.C_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:19:21.400952+00:00
-- url     : https://prove2.me/theorems/7e094534-a3f5-4f18-884f-5981f511413c
-- title:
--   aux phi Three BC: C eq
-- statement:
--   The aux phi Three BC construction uses the C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2546-L2548
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2546-L2548

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeBC.C_eq (b : windowBasedBumpFunctions) : C b = fun x => F b x - F b (2*x) := by sorry
