-- Prove2me | Theorems.hex_91.hex_6e.Thm_Auto_aux_fourScaleGaussian_memW0_add
-- name    : Auto.aux_fourScaleGaussian_memW0_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:52.997285+00:00
-- url     : https://prove2.me/theorems/916e4957-849b-437e-b028-b86d23074292
-- title:
--   Auto: aux four Scale Gaussian mem W0 add
-- statement:
--   The Wiener norm is closed under addition.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15030-L15053
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15030-L15053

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

theorem Auto.aux_fourScaleGaussian_memW0_add (f g : ℝ → ℂ) (hf : MemW0 f) (hg : MemW0 g) :
    MemW0 (fun x => f x + g x) := by sorry
