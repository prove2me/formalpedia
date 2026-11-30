-- Prove2me | Theorems.hex_96.hex_fb.Thm_Auto_aux_swapTwoLinearIsometry_apply
-- name    : Auto.aux_swapTwoLinearIsometry_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:57.767211+00:00
-- url     : https://prove2.me/theorems/96fb3f97-d6d1-5a66-bcec-f90ce5db640a
-- title:
--   Auto: aux swap Two Linear Isometry apply
-- statement:
--   The Auto construction uses the aux swap Two Linear Isometry apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2189-L2192
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L2189-L2192

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_swapTwoLinearIsometry_apply (u : EuclideanSpace ℝ (Fin 2)) :
    aux_swapTwoLinearIsometry u = aux_swapTwo u := by sorry
