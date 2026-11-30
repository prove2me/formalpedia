-- Prove2me | Theorems.hex_ca.hex_cd.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_two
-- name    : Auto.aux_standardBumpMultiplier_iteratedDeriv_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:55.166098+00:00
-- url     : https://prove2.me/theorems/cacd2662-5dd5-5732-96df-24f3f395aa4a
-- title:
--   Auto: aux standard Bump Multiplier iterated Deriv le two
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this is the order-two case of the
--   Fourier-multiplier estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4320-L4446
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4320-L4446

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

theorem Auto.aux_standardBumpMultiplier_iteratedDeriv_le_two (m : ℕ) (xi : ℝ) :
    ‖iteratedDeriv 2
      (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
      C_standardBumpPropertiesTilde m 2 := by sorry
