-- Prove2me | Theorems.hex_9a.hex_89.Thm_Auto_thetaTOffcenter_mass
-- name    : Auto.thetaTOffcenter_mass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:57:54.323973+00:00
-- url     : https://prove2.me/theorems/9a8910fb-7390-5b02-a36d-b5623771e442
-- title:
--   Auto: theta TOffcenter mass
-- statement:
--   The Auto construction uses the theta TOffcenter mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L308-L337
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L308-L337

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

theorem Auto.thetaTOffcenter_mass (R v : ℝ) (hR : 0 < R) :
    ∫ t : ℝ in Set.Icc 1 2, bracketBump (v - t * R) ^ 2 ≤ 2 * R⁻¹ := by sorry
