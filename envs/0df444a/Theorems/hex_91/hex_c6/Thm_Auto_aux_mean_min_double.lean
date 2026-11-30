-- Prove2me | Theorems.hex_91.hex_c6.Thm_Auto_aux_mean_min_double
-- name    : Auto.aux_mean_min_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:41.01135+00:00
-- url     : https://prove2.me/theorems/91c6938d-4f3b-44bd-b646-6c7b9ebbd574
-- title:
--   Auto: aux mean min double
-- statement:
--   The elementary min comparison used when passing from the lower to the upper scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16068-L16078
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16068-L16078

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

theorem Auto.aux_mean_min_double (z : ℝ) :
    min 1 (2 * z) ≤ 2 * min 1 z := by sorry
