-- Prove2me | Theorems.hex_5a.hex_c0.Thm_Auto_aux_uniPairDensity_compact
-- name    : Auto.aux_uniPairDensity_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:57:30.617945+00:00
-- url     : https://prove2.me/theorems/5ac0aab1-8a09-50a9-8dd0-cc528c485943
-- title:
--   Auto: aux uni Pair Density compact
-- statement:
--   The Auto construction uses the aux uni Pair Density compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L377-L378
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L377-L378

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_uniPairDensity_compact : HasCompactSupport aux_uniPairDensity := by sorry
