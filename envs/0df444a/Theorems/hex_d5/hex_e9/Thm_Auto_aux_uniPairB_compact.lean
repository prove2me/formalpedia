-- Prove2me | Theorems.hex_d5.hex_e9.Thm_Auto_aux_uniPairB_compact
-- name    : Auto.aux_uniPairB_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:20.118891+00:00
-- url     : https://prove2.me/theorems/d5e95ae9-59aa-56b0-b9e6-f32bea18b432
-- title:
--   Auto: aux uni Pair B compact
-- statement:
--   The Auto construction uses the aux uni Pair B compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L598-L599
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L598-L599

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

theorem Auto.aux_uniPairB_compact : HasCompactSupport aux_uniPairB := by sorry
