-- Prove2me | Theorems.hex_5c.hex_9e.Thm_Auto_aux_diagonalScaleComparisons
-- name    : Auto.aux_diagonalScaleComparisons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:10.097235+00:00
-- url     : https://prove2.me/theorems/5c9ea40f-91a8-4e40-a32f-02af17abc833
-- title:
--   Auto: aux diagonal Scale Comparisons
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this applies the scale geometry to the two bump terms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8529-L8552
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8529-L8552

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

theorem Auto.aux_diagonalScaleComparisons (N : ℕ) {t₀ t₁ x : ℝ}
    (ht : 0 < 2 * t₀) (hscale : 2 * t₀ ≤ t₁) :
    scaledBracketBump N (t₀ * (Real.sqrt 2)⁻¹) x ≤
      Real.sqrt 2 * scaledBracketBump N t₀ x ∧
    scaledBracketBump 2 (Real.sqrt (t₁ ^ 2 - t₀ ^ 2)) x ≤
      Real.sqrt 2 * scaledBracketBump 2 t₁ x := by sorry
