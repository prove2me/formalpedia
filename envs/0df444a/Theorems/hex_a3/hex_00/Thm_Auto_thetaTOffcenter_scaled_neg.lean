-- Prove2me | Theorems.hex_a3.hex_00.Thm_Auto_thetaTOffcenter_scaled_neg
-- name    : Auto.thetaTOffcenter_scaled_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:28.328345+00:00
-- url     : https://prove2.me/theorems/a300ad07-0e5c-4a48-b67d-79c0d78fd1e6
-- title:
--   Auto: theta TOffcenter scaled neg
-- statement:
--   The Auto construction uses the theta TOffcenter scaled neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L463-L467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L463-L467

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

theorem Auto.thetaTOffcenter_scaled_neg (x : ℝ) :
    scaledBracketBumpReal 2 1 (-x) = scaledBracketBumpReal 2 1 x := by sorry
