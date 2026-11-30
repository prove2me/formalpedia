-- Prove2me | Theorems.hex_b5.hex_57.Thm_Auto_aux_N3_111_term_le
-- name    : Auto.aux_N3_111_term_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:04.126129+00:00
-- url     : https://prove2.me/theorems/b557e847-ca88-4c6c-9a7a-b0ac095b7535
-- title:
--   Auto: aux N3 111 term le
-- statement:
--   The Auto construction uses the aux N3 111 term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12636-L12657
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12636-L12657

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

theorem Auto.aux_N3_111_term_le :
    C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft.extendLeft).length *
        (∏ j, C_gaussianBumpDecay
          ((OrderedFinpartition.atomic 1).extendLeft.extendLeft.partSize j) 5) ≤
      8463329722368000 := by sorry
