-- Prove2me | Theorems.hex_8c.hex_40.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_low
-- name    : Auto.aux_standardBumpMultiplier_iteratedDeriv_le_low
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:49:38.093327+00:00
-- url     : https://prove2.me/theorems/8c40e170-653c-4da8-b888-2f2f834bb50d
-- title:
--   Auto: aux standard Bump Multiplier iterated Deriv le low
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this combines the three sharp low-order
--   Fourier-multiplier bounds so that the final estimate can split at derivative order two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4453-L4461
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4453-L4461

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

theorem Auto.aux_standardBumpMultiplier_iteratedDeriv_le_low (m N : ℕ) (hN : N ≤ 2) (xi : ℝ) :
    ‖iteratedDeriv N
      (fun u : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) xi‖ ≤
      C_standardBumpPropertiesTilde m N := by sorry
