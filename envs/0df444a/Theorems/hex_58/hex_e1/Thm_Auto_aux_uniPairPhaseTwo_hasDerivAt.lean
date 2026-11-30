-- Prove2me | Theorems.hex_58.hex_e1.Thm_Auto_aux_uniPairPhaseTwo_hasDerivAt
-- name    : Auto.aux_uniPairPhaseTwo_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:37:03.915289+00:00
-- url     : https://prove2.me/theorems/58e171d9-09d8-5082-8eeb-49b86720e9d6
-- title:
--   Auto: aux uni Pair Phase Two has Deriv At
-- statement:
--   The Auto construction uses the aux uni Pair Phase Two has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L653-L662
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L653-L662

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

theorem Auto.aux_uniPairPhaseTwo_hasDerivAt (x : ℝ) :
    HasDerivAt aux_uniPairPhaseTwo (aux_uniPairPhaseThree x) x := by sorry
