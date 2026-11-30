-- Prove2me | Theorems.hex_9e.hex_5a.Thm_Auto_thetaTOffcenter_rpow_thirteen_halves
-- name    : Auto.thetaTOffcenter_rpow_thirteen_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:59.382762+00:00
-- url     : https://prove2.me/theorems/9e5ad865-71d2-5e9a-8021-69b73a42c2a4
-- title:
--   Auto: theta TOffcenter rpow thirteen halves
-- statement:
--   The Auto construction uses the theta TOffcenter rpow thirteen halves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L449-L461
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L449-L461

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

theorem Auto.thetaTOffcenter_rpow_thirteen_halves :
    Real.rpow (13 / 2 : ℝ) (3 / 2 : ℝ) ≤ 133 / 8 := by sorry
