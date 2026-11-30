-- Prove2me | Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
-- name    : Auto.aux_C_gaussianBumpDecay_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:28:58.702624+00:00
-- url     : https://prove2.me/theorems/6f5e5ad2-a74b-56d3-b8e2-637bab5900cd
-- title:
--   Auto: aux C gaussian Bump Decay nonneg
-- statement:
--   The Auto construction uses the aux C gaussian Bump Decay nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11406-L11409
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11406-L11409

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

theorem Auto.aux_C_gaussianBumpDecay_nonneg (m N : ℕ) :
    0 ≤ C_gaussianBumpDecay m N := by sorry
