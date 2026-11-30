-- Prove2me | Theorems.hex_c0.hex_1c.Thm_Auto_aux_phiThreeSmall_B_mul_C_zero
-- name    : Auto.aux_phiThreeSmall.B_mul_C_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:24.792543+00:00
-- url     : https://prove2.me/theorems/c01cfa1a-864d-4474-ad93-f02baee43c3c
-- title:
--   aux phi Three Small: B mul C zero
-- statement:
--   The aux phi Three Small construction uses the B mul C zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2959-L2974
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2959-L2974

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
open Auto.aux_phiThreeSmall
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeSmall.B_mul_C_zero (b : windowBasedBumpFunctions) (k : ℤ) (hk : k < -2) :
    B b k * C b = 0 := by sorry
