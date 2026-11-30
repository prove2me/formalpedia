-- Prove2me | Theorems.hex_b5.hex_7f.Thm_Auto_aux_uniPairProfile_iteratedDeriv_hasDerivAt
-- name    : Auto.aux_uniPairProfile_iteratedDeriv_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:55.559732+00:00
-- url     : https://prove2.me/theorems/b57f8362-807d-5c7a-962f-eb321fbddab4
-- title:
--   Auto: aux uni Pair Profile iterated Deriv has Deriv At
-- statement:
--   The Auto construction uses the aux uni Pair Profile iterated Deriv has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L616-L623
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L616-L623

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

theorem Auto.aux_uniPairProfile_iteratedDeriv_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n aux_uniPairProfile)
      (iteratedDeriv (n + 1) aux_uniPairProfile x) x := by sorry
