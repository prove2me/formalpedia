-- Prove2me | Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
-- name    : Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:43:53.421182+00:00
-- url     : https://prove2.me/theorems/4b8b4bd9-66e4-57ab-855a-23b1a59ba154
-- title:
--   Auto: aux diagonal Square Root scaled Bracket Bump Real two eq
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this specializes the real-exponent bracket bump to exponent two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8292-L8298
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8292-L8298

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

theorem Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq (s x : ℝ) :
    scaledBracketBumpReal 2 s x = scaledBracketBump 2 s x := by sorry
