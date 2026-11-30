-- Prove2me | Theorems.hex_d6.hex_0e.Thm_Auto_aux_standardBump_base_sinc_abs_le_majorant
-- name    : Auto.aux_standardBump_base_sinc_abs_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:42:45.039162+00:00
-- url     : https://prove2.me/theorems/d60e169d-6c58-53ca-b385-8360ab6c0fcc
-- title:
--   Auto: aux standard Bump base sinc abs le majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is a global decay bound for the initial, long-interval sinc factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1738-L1755
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1738-L1755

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

theorem Auto.aux_standardBump_base_sinc_abs_le_majorant (x : ℝ) :
    |aux_intervalIndicatorFourier (3 / 4) x| ≤ 3 * (1 + |x|)⁻¹ := by sorry
