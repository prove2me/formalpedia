-- Prove2me | Theorems.hex_53.hex_13.Thm_Auto_aux_C_faaDiBruno_bound
-- name    : Auto.aux_C_faaDiBruno_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:02:54.346852+00:00
-- url     : https://prove2.me/theorems/5313ee96-6763-5da4-a7fb-9bfdb923aa13
-- title:
--   Auto: aux C faa Di Bruno bound
-- statement:
--   The Auto construction uses the aux C faa Di Bruno bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12093-L12100
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12093-L12100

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

theorem Auto.aux_C_faaDiBruno_bound (N : ℕ) :
    C_faaDiBruno N ≤ (2 : ℝ) ^ (10 * (N + 1) ^ 3) := by sorry
