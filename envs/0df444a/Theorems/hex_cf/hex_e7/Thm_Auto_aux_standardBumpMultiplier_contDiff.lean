-- Prove2me | Theorems.hex_cf.hex_e7.Thm_Auto_aux_standardBumpMultiplier_contDiff
-- name    : Auto.aux_standardBumpMultiplier_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:48:45.311051+00:00
-- url     : https://prove2.me/theorems/cfe77771-19b1-5b49-af9a-c35a30ca95a9
-- title:
--   Auto: aux standard Bump Multiplier cont Diff
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this supplies the smoothness hypothesis for
--   the polynomial Fourier multiplier $(2\pi i\xi)^m$ in the Leibniz estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4157-L4164
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4157-L4164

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

theorem Auto.aux_standardBumpMultiplier_contDiff (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) := by sorry
