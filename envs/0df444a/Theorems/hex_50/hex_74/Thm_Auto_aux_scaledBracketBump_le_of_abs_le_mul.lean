-- Prove2me | Theorems.hex_50.hex_74.Thm_Auto_aux_scaledBracketBump_le_of_abs_le_mul
-- name    : Auto.aux_scaledBracketBump_le_of_abs_le_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:46.516322+00:00
-- url     : https://prove2.me/theorems/50748448-702e-457a-b6dd-948976c21f25
-- title:
--   Auto: aux scaled Bracket Bump le of abs le mul
-- statement:
--   Source label `Auto.bump_triangle`; auxiliary for
--    `bump_triangle`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6308-L6342
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6308-L6342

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

theorem Auto.aux_scaledBracketBump_le_of_abs_le_mul (N : ℕ) {A s u w : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hA : 0 < A) (h : |w| ≤ A * |u|) :
    scaledBracketBump N s u ≤
      max (A ^ N) (A⁻¹ ^ N) * scaledBracketBump N s w := by sorry
