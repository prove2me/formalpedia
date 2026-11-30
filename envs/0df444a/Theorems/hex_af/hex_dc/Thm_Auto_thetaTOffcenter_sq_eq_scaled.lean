-- Prove2me | Theorems.hex_af.hex_dc.Thm_Auto_thetaTOffcenter_sq_eq_scaled
-- name    : Auto.thetaTOffcenter_sq_eq_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:34:59.797984+00:00
-- url     : https://prove2.me/theorems/afdc726c-4a67-5556-bcff-0a9fb1c7ee14
-- title:
--   Auto: theta TOffcenter sq eq scaled
-- statement:
--   The Auto construction uses the theta TOffcenter sq eq scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L297-L306
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L297-L306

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

theorem Auto.thetaTOffcenter_sq_eq_scaled (x : ℝ) :
    bracketBump x ^ 2 = scaledBracketBumpReal 2 1 x := by sorry
