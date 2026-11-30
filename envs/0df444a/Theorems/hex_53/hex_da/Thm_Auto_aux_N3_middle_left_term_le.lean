-- Prove2me | Theorems.hex_53.hex_da.Thm_Auto_aux_N3_middle_left_term_le
-- name    : Auto.aux_N3_middle_left_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:03:31.801221+00:00
-- url     : https://prove2.me/theorems/53dac81b-f5e3-5511-b3cb-157e6a125bb3
-- title:
--   Auto: aux N3 middle left term le
-- statement:
--   The Auto construction uses the aux N3 middle left term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12680-L12707
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12680-L12707

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_N3_middle_left_term_le :
    C_derivativeEstimateForG
        (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft).length *
        (∏ j, C_gaussianBumpDecay
          ((((OrderedFinpartition.atomic 1).extendMiddle
            aux_faaAtomicOneIndex).extendLeft).partSize j) 5) ≤
      459542937600 := by sorry
