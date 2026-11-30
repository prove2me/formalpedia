-- Prove2me | Theorems.hex_5a.hex_66.Thm_Auto_aux_faaDiBruno_scaledGaussian_range
-- name    : Auto.aux_faaDiBruno_scaledGaussian_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:45:29.391237+00:00
-- url     : https://prove2.me/theorems/5a661c9f-ef5c-5a98-af6c-2843ec716d34
-- title:
--   Auto: aux faa Di Bruno scaled Gaussian range
-- statement:
--   The Auto construction uses the aux faa Di Bruno scaled Gaussian range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11536-L11558
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11536-L11558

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

theorem Auto.aux_faaDiBruno_scaledGaussian_range {t xi : ℝ}
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    Auto.gaussian (t * xi) ∈ Set.Icc (0 : ℝ) (Real.exp (-3 * Real.pi / 16)) := by sorry
