-- Prove2me | Theorems.hex_d4.hex_b1.Thm_Auto_constantDiagonalSquareRoot
-- name    : Auto.constantDiagonalSquareRoot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:26:47.517475+00:00
-- url     : https://prove2.me/theorems/d4b1e645-531f-577a-a05d-c71c137ad92b
-- title:
--   Auto: constant Diagonal Square Root
-- statement:
--   **Lemma (constant $C_{\text{diagonal square root},N}$).**
--
--   For every $N\ge1$,
--
--   $$
--   C_{\text{diagonal square root},N}
--   \le2^{1+\max((N+1)^2,12)}.
--   $$
--
--   Moreover,
--
--   $$
--   C_{\text{diagonal square root},2}=51\cdot2^6\sqrt2<2^{13}.
--   $$
--
--   See also `Auto.diagonalSquareRoot`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9897-L9936
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9897-L9936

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

theorem Auto.constantDiagonalSquareRoot :
    (∀ N : ℕ, 1 ≤ N →
      C_diagonalSquareRoot N ≤ (2 : ℝ) ^ (1 + max ((N + 1) ^ 2) 12)) ∧
    C_diagonalSquareRoot 2 = 51 * 2 ^ 6 * Real.sqrt 2 ∧
    C_diagonalSquareRoot 2 < 2 ^ 13 := by sorry
