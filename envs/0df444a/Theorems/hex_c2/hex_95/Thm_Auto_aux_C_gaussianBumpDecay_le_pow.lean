-- Prove2me | Theorems.hex_c2.hex_95.Thm_Auto_aux_C_gaussianBumpDecay_le_pow
-- name    : Auto.aux_C_gaussianBumpDecay_le_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:17.353335+00:00
-- url     : https://prove2.me/theorems/c295c771-00d4-513e-851e-67bbe40ea0d7
-- title:
--   Auto: aux C gaussian Bump Decay le pow
-- statement:
--   The Auto construction uses the aux C gaussian Bump Decay le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11875-L11943
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11875-L11943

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

theorem Auto.aux_C_gaussianBumpDecay_le_pow (N m : ℕ) (hm : m ≤ N) :
    C_gaussianBumpDecay m (N + 2) ≤ (2 : ℝ) ^ (2 * N ^ 2 + 14 * N + 10) := by sorry
