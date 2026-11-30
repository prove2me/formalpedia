-- Prove2me | Theorems.hex_9f.hex_69.Thm_Auto_aux_inv_two_pi_sq_lt_one_18
-- name    : Auto.aux_inv_two_pi_sq_lt_one_18
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:56:38.344788+00:00
-- url     : https://prove2.me/theorems/9f69f316-2e53-5efa-88ad-e256199c4d83
-- title:
--   Auto: aux inv two pi sq lt one 18
-- statement:
--   The Auto construction uses the aux inv two pi sq lt one 18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10931-L10941
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10931-L10941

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

theorem Auto.aux_inv_two_pi_sq_lt_one_18 :
    (2 * Real.pi ^ 2)⁻¹ < (1 / 18 : ℝ) := by sorry
