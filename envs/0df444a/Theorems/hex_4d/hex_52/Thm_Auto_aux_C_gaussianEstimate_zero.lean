-- Prove2me | Theorems.hex_4d.hex_52.Thm_Auto_aux_C_gaussianEstimate_zero
-- name    : Auto.aux_C_gaussianEstimate_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:24.002817+00:00
-- url     : https://prove2.me/theorems/4d5273bb-4202-4981-ae27-6b55d66aae04
-- title:
--   Auto: aux C gaussian Estimate zero
-- statement:
--   The Auto construction uses the aux C gaussian Estimate zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10961-L10963
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10961-L10963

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

theorem Auto.aux_C_gaussianEstimate_zero :
    C_gaussianEstimate 0 ≤ (2 : ℝ) ^ (7 * (0 + 1) ^ 2) := by sorry
