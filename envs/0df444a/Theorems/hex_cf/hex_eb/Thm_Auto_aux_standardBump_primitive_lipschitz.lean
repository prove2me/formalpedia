-- Prove2me | Theorems.hex_cf.hex_eb.Thm_Auto_aux_standardBump_primitive_lipschitz
-- name    : Auto.aux_standardBump_primitive_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:06.473946+00:00
-- url     : https://prove2.me/theorems/cfeb1f78-4c42-4adc-a3a9-c24ad7802de8
-- title:
--   Auto: aux standard Bump primitive lipschitz
-- statement:
--   For the sharp derivative bounds used by `existsUniversalPair`, a bounded primitive is
--   Lipschitz with the same bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1011-L1056
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1011-L1056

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

theorem Auto.aux_standardBump_primitive_lipschitz
    (f : ℝ → ℝ) (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∀ x y : ℝ, |(∫ t : ℝ in 0..x, f t) - (∫ t : ℝ in 0..y, f t)| ≤ |x - y| := by sorry
