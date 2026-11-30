-- Prove2me | Theorems.hex_4d.hex_17.Thm_Auto_aux_C_faaDiBruno_nonneg
-- name    : Auto.aux_C_faaDiBruno_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:56:33.231061+00:00
-- url     : https://prove2.me/theorems/4d17887d-fac0-59fc-8f2e-61a981a800ff
-- title:
--   Auto: aux C faa Di Bruno nonneg
-- statement:
--   The Auto construction uses the aux C faa Di Bruno nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11411-L11422
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11411-L11422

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

theorem Auto.aux_C_faaDiBruno_nonneg (N : ℕ) : 0 ≤ C_faaDiBruno N := by sorry
