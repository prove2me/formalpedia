-- Prove2me | Theorems.hex_d6.hex_5f.Thm_Auto_aux_smoothing_indicator_Ico_ae_eq_Icc
-- name    : Auto.aux_smoothing_indicator_Ico_ae_eq_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:03:02.879432+00:00
-- url     : https://prove2.me/theorems/d65fd588-094d-56a7-9721-aa2a0b1e7a79
-- title:
--   Auto: aux smoothing indicator Ico ae eq Icc
-- statement:
--   The Auto construction uses the aux smoothing indicator Ico ae eq Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1107-L1124
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1107-L1124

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

theorem Auto.aux_smoothing_indicator_Ico_ae_eq_Icc :
    aux_indicator (Set.Ico (0 : ℝ) 1) =ᵐ[volume]
      aux_indicator (Set.Icc (0 : ℝ) 1) := by sorry
