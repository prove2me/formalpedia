-- Prove2me | Theorems.hex_d9.hex_57.Thm_Auto_aux_standardBump_weighted_norm_integrable
-- name    : Auto.aux_standardBump_weighted_norm_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:03:08.592799+00:00
-- url     : https://prove2.me/theorems/d95717c9-d245-53ab-8359-81254aee7d95
-- title:
--   Auto: aux standard Bump weighted norm integrable
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   supplies every absolute polynomial moment needed to differentiate the Fourier transform of the
--   standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3368-L3380
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3368-L3380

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

theorem Auto.aux_standardBump_weighted_norm_integrable (N : ℕ) :
    Integrable (fun x : ℝ => |x| ^ N * ‖(standardBump x : ℂ)‖) := by sorry
