-- Prove2me | Theorems.hex_da.hex_ca.Thm_Auto_thetaTOffcenter_large
-- name    : Auto.thetaTOffcenter_large
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:58:01.323181+00:00
-- url     : https://prove2.me/theorems/dacab63e-b43d-524a-aac4-0de8c974458f
-- title:
--   Auto: theta TOffcenter large
-- statement:
--   The Auto construction uses the theta TOffcenter large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L379-L400
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L379-L400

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

theorem Auto.thetaTOffcenter_large (R v t : ℝ) (hR : 0 < R) (hv : 3 * R ≤ |v|)
    (ht : t ∈ Set.Icc 1 2) :
    bracketBump (v - t * R) ≤ 3 * bracketBump v := by sorry
