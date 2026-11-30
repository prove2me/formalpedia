-- Prove2me | Theorems.hex_80.hex_44.Thm_Auto_aux_faaDiBruno_scale_tail
-- name    : Auto.aux_faaDiBruno_scale_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:48.489381+00:00
-- url     : https://prove2.me/theorems/80446cf9-0966-4aed-801b-766b054c00f5
-- title:
--   Auto: aux faa Di Bruno scale tail
-- statement:
--   The Auto construction uses the aux faa Di Bruno scale tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11455-L11512
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11455-L11512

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

theorem Auto.aux_faaDiBruno_scale_tail (N : ℕ) {t xi : ℝ}
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    t ^ N * bracketBump (t * xi) ^ (N + 2) ≤
      (2 : ℝ) ^ (N + 1) * |xi|⁻¹ ^ 2 := by sorry
