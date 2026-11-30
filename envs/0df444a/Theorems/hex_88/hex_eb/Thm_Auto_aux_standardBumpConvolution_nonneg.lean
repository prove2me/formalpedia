-- Prove2me | Theorems.hex_88.hex_eb.Thm_Auto_aux_standardBumpConvolution_nonneg
-- name    : Auto.aux_standardBumpConvolution_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:47.884601+00:00
-- url     : https://prove2.me/theorems/88ebddc3-6a8e-5132-bd00-056f50bc853f
-- title:
--   Auto: aux standard Bump Convolution nonneg
-- statement:
--   For `Auto.standardBumpProperties`, convolution preserves
--    nonnegativity of real densities.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1178-L1182
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1178-L1182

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

theorem Auto.aux_standardBumpConvolution_nonneg (f g : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x := by sorry
