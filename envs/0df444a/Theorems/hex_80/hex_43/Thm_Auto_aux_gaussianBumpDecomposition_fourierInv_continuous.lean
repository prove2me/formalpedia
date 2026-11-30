-- Prove2me | Theorems.hex_80.hex_43.Thm_Auto_aux_gaussianBumpDecomposition_fourierInv_continuous
-- name    : Auto.aux_gaussianBumpDecomposition_fourierInv_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:22.146531+00:00
-- url     : https://prove2.me/theorems/8043cad5-78db-5035-a1ad-c8413cab3a5d
-- title:
--   Auto: aux gaussian Bump Decomposition fourier Inv continuous
-- statement:
--   Auxiliary for gaussianBumpDecomposition: inverse Fourier transforms of integrable
--   functions are continuous.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14571-L14576
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14571-L14576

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

theorem Auto.aux_gaussianBumpDecomposition_fourierInv_continuous (f : ℝ → ℂ) (hf : Integrable f) :
    Continuous (FourierTransformInv.fourierInv f) := by sorry
