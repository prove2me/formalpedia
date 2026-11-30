-- Prove2me | Theorems.hex_69.hex_1e.Thm_Auto_aux_fourier_standardBumpFinite_succ_tendsto
-- name    : Auto.aux_fourier_standardBumpFinite_succ_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:21.893965+00:00
-- url     : https://prove2.me/theorems/691e9214-1586-47d8-99b4-f43879df6e95
-- title:
--   Auto: aux fourier standard Bump Finite succ tendsto
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this passes the $L^1$ convergence of finite standard
--   bumps to pointwise convergence of their Fourier transforms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2920-L2935
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2920-L2935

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

theorem Auto.aux_fourier_standardBumpFinite_succ_tendsto (xi : ℝ) :
    Tendsto (fun n : ℕ => 𝓕 (fun x : ℝ => (standardBumpFinite (n + 1) x : ℂ)) xi)
      atTop (nhds (𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi)) := by sorry
