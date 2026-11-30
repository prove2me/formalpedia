-- Prove2me | Theorems.hex_d4.hex_c3.Thm_Auto_phiThreeSchwartz_apply
-- name    : Auto.phiThreeSchwartz_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:02:55.79646+00:00
-- url     : https://prove2.me/theorems/d4c34399-7023-59d8-a771-d48a00c76d98
-- title:
--   Auto: phi Three Schwartz apply
-- statement:
--   The real Schwartz realization agrees pointwise with the raw bump `phiThree`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3458-L3463
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L3458-L3463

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

theorem Auto.phiThreeSchwartz_apply (b : windowBasedBumpFunctions) (k : ℤ) (x : ℝ) :
    phiThreeSchwartz b k x = windowBasedBumpFunctions.phiThree b k x := by sorry
