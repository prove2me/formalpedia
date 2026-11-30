-- Prove2me | Theorems.hex_cb.hex_47.Thm_Auto_aux_faaDiBruno_scaledGaussian_bound
-- name    : Auto.aux_faaDiBruno_scaledGaussian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:57.567382+00:00
-- url     : https://prove2.me/theorems/cb47073a-24a8-5e75-a1c5-f8a161cb62a2
-- title:
--   Auto: aux faa Di Bruno scaled Gaussian bound
-- statement:
--   The Auto construction uses the aux faa Di Bruno scaled Gaussian bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11523-L11534
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11523-L11534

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

theorem Auto.aux_faaDiBruno_scaledGaussian_bound (N k : ℕ) {t xi : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv k (fun y : ℝ => Auto.gaussian (t * y)) xi| ≤
      t ^ k * C_gaussianBumpDecay k (N + 2) * bracketBump (t * xi) ^ (N + 2) := by sorry
