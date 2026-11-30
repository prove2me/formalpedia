-- Prove2me | Theorems.hex_9e.hex_29.Thm_Auto_aux_thetaTilde_frequencyAnnulus_abs_upper
-- name    : Auto.aux_thetaTilde_frequencyAnnulus_abs_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:05:56.391838+00:00
-- url     : https://prove2.me/theorems/9e298504-6bd8-480f-8ca2-3c19f5a10edf
-- title:
--   Auto: aux theta Tilde frequency Annulus abs upper
-- statement:
--   The Auto construction uses the aux theta Tilde frequency Annulus abs upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4904-L4910
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L4904-L4910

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

theorem Auto.aux_thetaTilde_frequencyAnnulus_abs_upper {xi : ℝ}
    (hxi : xi ∈ aux_frequencyAnnulus) : |xi| ≤ 1 := by sorry
