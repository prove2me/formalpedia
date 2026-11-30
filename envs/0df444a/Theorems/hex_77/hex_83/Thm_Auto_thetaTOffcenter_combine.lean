-- Prove2me | Theorems.hex_77.hex_83.Thm_Auto_thetaTOffcenter_combine
-- name    : Auto.thetaTOffcenter_combine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:42.574899+00:00
-- url     : https://prove2.me/theorems/77837124-5cf7-40cc-9236-ac3941b88bb2
-- title:
--   Auto: theta TOffcenter combine
-- statement:
--   The Auto construction uses the theta TOffcenter combine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L415-L423
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L415-L423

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

theorem Auto.thetaTOffcenter_combine (R : ℝ) (hR : 0 < R) :
    Real.rpow R (-(1 / 2 : ℝ)) * R⁻¹ = Real.rpow R (-(3 / 2 : ℝ)) := by sorry
