-- Prove2me | Theorems.hex_c8.hex_57.Thm_Auto_aux_compareBracketsNat
-- name    : Auto.aux_compareBracketsNat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:51.696401+00:00
-- url     : https://prove2.me/theorems/c857feda-0d31-4ba0-afe9-1a6cc5ba7729
-- title:
--   Auto: aux compare Brackets Nat
-- statement:
--   For source label `Auto.compare_brackets` and public theorem
--    `compare_brackets`, this
--   supplies the natural-exponent specialization needed by the subsequent auxiliary estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6219-L6238
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6219-L6238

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

theorem Auto.aux_compareBracketsNat (N : ℕ) {lam mu s x y : ℝ}
    (hs : 0 < s) (_hN : 0 < N) (hlam : 0 < lam) (hlammu : lam ≤ mu)
    (hmuone : 1 ≤ mu) (hxy : lam * |y| ≤ mu * |x|) :
    mu⁻¹ ^ N * scaledBracketBump N s x ≤ lam⁻¹ ^ N * scaledBracketBump N s y := by sorry
