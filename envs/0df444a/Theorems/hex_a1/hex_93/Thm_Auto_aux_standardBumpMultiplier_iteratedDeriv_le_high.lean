-- Prove2me | Theorems.hex_a1.hex_93.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_high
-- name    : Auto.aux_standardBumpMultiplier_iteratedDeriv_le_high
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:04.203696+00:00
-- url     : https://prove2.me/theorems/a193f3fe-6f67-5fba-8104-28db6f3dbf6b
-- title:
--   Auto: aux standard Bump Multiplier iterated Deriv le high
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this is the pointwise high-order part of the
--   Fourier-multiplier profile.  The orders zero, one, and two are handled separately with sharper
--   moment estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4508-L4555
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4508-L4555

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

theorem Auto.aux_standardBumpMultiplier_iteratedDeriv_le_high (m N : ℕ) (hN : 3 ≤ N) (xi : ℝ) :
    ‖iteratedDeriv N
      (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
      C_standardBumpPropertiesTilde m N := by sorry
