-- Prove2me | Theorems.hex_7b.hex_05.Thm_Auto_aux_standardBumpFinite_tendsto_integral_norm
-- name    : Auto.aux_standardBumpFinite_tendsto_integral_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:07.738746+00:00
-- url     : https://prove2.me/theorems/7b057e37-a848-46d7-a7cf-fc291f48d4d4
-- title:
--   Auto: aux standard Bump Finite tendsto integral norm
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this converts the established $L^1$ convergence into
--   convergence of the ordinary real integral of the absolute error.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2865-L2884
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2865-L2884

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

theorem Auto.aux_standardBumpFinite_tendsto_integral_norm :
    Tendsto (fun n : ℕ => ∫ x : ℝ, |standardBumpFinite n x - standardBump x|)
      atTop (nhds 0) := by sorry
