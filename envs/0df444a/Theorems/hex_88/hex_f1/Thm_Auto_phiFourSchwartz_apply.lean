-- Prove2me | Theorems.hex_88.hex_f1.Thm_Auto_phiFourSchwartz_apply
-- name    : Auto.phiFourSchwartz_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:51.926746+00:00
-- url     : https://prove2.me/theorems/88f14152-e2d2-45a5-8b74-660f730d7bdc
-- title:
--   Auto: phi Four Schwartz apply
-- statement:
--   `phiFourSchwartz` has exactly the raw function used in the smoothing
--   decomposition as its coercion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5325-L5329
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5325-L5329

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

theorem Auto.phiFourSchwartz_apply (b : windowBasedBumpFunctions) (k : ℤ) (x : ℝ) :
    phiFourSchwartz b k x = windowBasedBumpFunctions.phiFour b k x := by sorry
