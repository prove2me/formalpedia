-- Prove2me | Theorems.hex_97.hex_cf.Thm_Auto_aux_derivativeEstimateForG_iteratedDeriv_pos
-- name    : Auto.aux_derivativeEstimateForG_iteratedDeriv_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:02.013346+00:00
-- url     : https://prove2.me/theorems/97cf2596-9bd4-41f1-a9ec-6e5d6f28a1db
-- title:
--   Auto: aux derivative Estimate For G iterated Deriv pos
-- statement:
--   For `derivativeEstimateForG`, this is the explicit positive-order derivative formula for
--   `x ↦ (1 - x)^ν - 1`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11284-L11306
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11284-L11306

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

theorem Auto.aux_derivativeEstimateForG_iteratedDeriv_pos (N : ℕ) (hN : 0 < N) (nu x : ℝ) :
    iteratedDeriv N (fun y : ℝ => (1 - y) ^ nu - 1) x =
      (-1 : ℝ) ^ N * (descPochhammer ℝ N).eval nu *
        (1 - x) ^ (nu - (N : ℝ)) := by sorry
