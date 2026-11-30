-- Prove2me | Theorems.hex_9e.hex_1d.Thm_Auto_aux_thetaTilde_linearComplex_norm_le_eight
-- name    : Auto.aux_thetaTilde_linearComplex_norm_le_eight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:02.170502+00:00
-- url     : https://prove2.me/theorems/9e1d2103-861a-42a4-8fe9-efb12bad2229
-- title:
--   Auto: aux theta Tilde linear Complex norm le eight
-- statement:
--   The Auto construction uses the aux theta Tilde linear Complex norm le eight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4917-L4920
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4917-L4920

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

theorem Auto.aux_thetaTilde_linearComplex_norm_le_eight :
    ‖(2 * Real.pi * Complex.I : ℂ)‖ ≤ 8 := by sorry
