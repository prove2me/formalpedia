-- Prove2me | Theorems.hex_c6.hex_f2.Thm_Auto_tBumpSchwartz_apply
-- name    : Auto.tBumpSchwartz_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:39:00.405973+00:00
-- url     : https://prove2.me/theorems/c6f2695a-8c0d-5798-9d98-b8ef4f22798d
-- title:
--   Auto: t Bump Schwartz apply
-- statement:
--   The coercion of `tBumpSchwartz` is the raw logarithmic derivative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5337-L5345
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5337-L5345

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

theorem Auto.tBumpSchwartz_apply (phi : SchwartzMap ℝ ℝ) (x : ℝ) :
    tBumpSchwartz phi x = aux_sd_T (fun u : ℝ ↦ phi u) x := by sorry
