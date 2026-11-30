-- Prove2me | Theorems.hex_c3.hex_4d.Thm_Auto_aux_faaAtomicOne_extendLeft_sum_middle
-- name    : Auto.aux_faaAtomicOne_extendLeft_sum_middle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:03:27.846225+00:00
-- url     : https://prove2.me/theorems/c34d9d21-0d22-55e6-9f99-888fbd7606a8
-- title:
--   Auto: aux faa Atomic One extend Left sum middle
-- statement:
--   The Auto construction uses the aux faa Atomic One extend Left sum middle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12521-L12528
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12521-L12528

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

theorem Auto.aux_faaAtomicOne_extendLeft_sum_middle (F : OrderedFinpartition 3 → ℝ) :
    (∑ x : Fin (OrderedFinpartition.atomic 1).extendLeft.length,
      F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x)) =
      F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (0 : Fin 2)) +
        F ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (1 : Fin 2)) := by sorry
