-- Prove2me | Theorems.hex_57.hex_09.Thm_Auto_aux_diagonalSquareRoot_representation
-- name    : Auto.aux_diagonalSquareRoot_representation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:52.336221+00:00
-- url     : https://prove2.me/theorems/5709045c-d33b-57be-ac24-cb9bfb43b9cb
-- title:
--   Auto: aux diagonal Square Root representation
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this is the real convolution representation from the proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8232-L8244
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8232-L8244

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

theorem Auto.aux_diagonalSquareRoot_representation {t₀ t₁ : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) (x : ℝ) :
    diagonalSquareRoot t₀ t₁ x =
      gaussianRescale (t₀ * (Real.sqrt 2)⁻¹) x -
        ∫ y : ℝ, gaussianRescale (t₀ * (Real.sqrt 2)⁻¹) (x - y) *
          aux_diagonalSquareRoot_rhoScale (Real.sqrt (t₁ ^ 2 - t₀ ^ 2)) y := by sorry
