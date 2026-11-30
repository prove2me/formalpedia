-- Prove2me | Theorems.hex_7d.hex_e8.Thm_Auto_thetaTOffcenter_rpow_three
-- name    : Auto.thetaTOffcenter_rpow_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:48.82001+00:00
-- url     : https://prove2.me/theorems/7de8dc30-e2ce-510e-8e36-5b86786b6657
-- title:
--   Auto: theta TOffcenter rpow three
-- statement:
--   The Auto construction uses the theta TOffcenter rpow three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L425-L433
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L425-L433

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

theorem Auto.thetaTOffcenter_rpow_three : Real.rpow 3 (3 / 2 : ℝ) ≤ 6 := by sorry
