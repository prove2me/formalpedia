-- Prove2me | Theorems.hex_89.hex_3a.Thm_Auto_aux_smoothing_G_mul_R_integrable
-- name    : Auto.aux_smoothing_G_mul_R_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:47.842589+00:00
-- url     : https://prove2.me/theorems/893ae944-92ef-4c81-93d9-9de9ec4bbc8c
-- title:
--   Auto: aux smoothing G mul R integrable
-- statement:
--   The Auto construction uses the aux smoothing G mul R integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1411-L1420
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1411-L1420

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

theorem Auto.aux_smoothing_G_mul_R_integrable
    (b : windowBasedBumpFunctions) (ell : ℤ) (x : ℝ) :
    Integrable (fun y : ℝ => aux_smoothing_G b y * aux_smoothing_R b ell (x - y)) := by sorry
