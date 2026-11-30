-- Prove2me | Theorems.hex_d2.hex_f6.Thm_Auto_aux_secondGaussian_tail_closed_le_four
-- name    : Auto.aux_secondGaussian_tail_closed_le_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:41.81361+00:00
-- url     : https://prove2.me/theorems/d2f6f4f5-aff2-4567-be74-a685d97ae990
-- title:
--   Auto: aux second Gaussian tail closed le four
-- statement:
--   For `Auto.secondGaussianEstimate`, the closed quadratic tail
--    is uniformly bounded
--   by four.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13455-L13467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13455-L13467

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

theorem Auto.aux_secondGaussian_tail_closed_le_four (x : ℝ) :
    (if (1 / 2 : ℝ) ≤ |x| then |x| ^ (-2 : ℝ) else 0) ≤ 4 := by sorry
