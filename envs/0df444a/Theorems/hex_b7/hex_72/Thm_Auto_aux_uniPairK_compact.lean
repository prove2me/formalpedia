-- Prove2me | Theorems.hex_b7.hex_72.Thm_Auto_aux_uniPairK_compact
-- name    : Auto.aux_uniPairK_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:26.19749+00:00
-- url     : https://prove2.me/theorems/b7721b72-777f-41d4-8a34-d8b0164791ae
-- title:
--   Auto: aux uni Pair K compact
-- statement:
--   The Auto construction uses the aux uni Pair K compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L315-L316
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L315-L316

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

theorem Auto.aux_uniPairK_compact : HasCompactSupport aux_uniPairK := by sorry
