-- Prove2me | Theorems.hex_b8.hex_6c.Thm_Auto_aux_fourScaleGaussian_assemble
-- name    : Auto.aux_fourScaleGaussian_assemble
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:09.910813+00:00
-- url     : https://prove2.me/theorems/b86c14de-6232-4615-a5b5-baf2b1d6cd16
-- title:
--   Auto: aux four Scale Gaussian assemble
-- statement:
--   Combine the three Wiener estimates supplied by the Gaussian decomposition.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15230-L15255
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15230-L15255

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

theorem Auto.aux_fourScaleGaussian_assemble (rho varrho0 varrho1 varrho2 : ℝ → ℂ)
    (A B : ℝ) (hB : 0 ≤ B) (sMinus sPlus : ℝ → ℝ)
    (hsMinus : ∀ x : ℝ, 0 ≤ sMinus x)
    (hdecomp : ∀ x : ℝ, rho x = (varrho0 x + varrho1 x) + varrho2 x)
    (h0mem : MemW0 varrho0) (h1mem : MemW0 varrho1) (h2mem : MemW0 varrho2)
    (h0 : ∀ x : ℝ, ‖varrho0 x‖ ≤ A * sMinus x)
    (h1 : ∀ x : ℝ, ‖varrho1 x‖ ≤ A * sPlus x)
    (h2 : ∀ x : ℝ, ‖varrho2 x‖ ≤ B * sPlus x) :
    MemW0 rho ∧ ∀ x : ℝ, ‖rho x‖ ≤ (A + B) * (sMinus x + sPlus x) := by sorry
