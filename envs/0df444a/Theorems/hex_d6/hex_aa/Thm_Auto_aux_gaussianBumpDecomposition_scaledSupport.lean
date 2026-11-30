-- Prove2me | Theorems.hex_d6.hex_aa.Thm_Auto_aux_gaussianBumpDecomposition_scaledSupport
-- name    : Auto.aux_gaussianBumpDecomposition_scaledSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:35.992129+00:00
-- url     : https://prove2.me/theorems/d6aab606-965c-5c12-90f0-14d1add1fdc2
-- title:
--   Auto: aux gaussian Bump Decomposition scaled Support
-- statement:
--   Auxiliary for gaussianBumpDecomposition: compact support is preserved by a positive
--   frequency rescaling.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14237-L14253
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14237-L14253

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

theorem Auto.aux_gaussianBumpDecomposition_scaledSupport {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hsupp : tsupport f ⊆ Set.Icc (-1 : ℝ) 1) :
    HasCompactSupport (fun x : ℝ => f (a * x)) := by sorry
