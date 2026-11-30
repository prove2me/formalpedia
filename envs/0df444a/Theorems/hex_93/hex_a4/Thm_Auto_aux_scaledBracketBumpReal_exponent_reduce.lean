-- Prove2me | Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
-- name    : Auto.aux_scaledBracketBumpReal_exponent_reduce
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:03:10.980906+00:00
-- url     : https://prove2.me/theorems/93a4bc9b-15da-5b60-b6f8-d60574ee537b
-- title:
--   Auto: aux scaled Bracket Bump Real exponent reduce
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   lowers a real bracket exponent.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6914-L6922
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6914-L6922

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

theorem Auto.aux_scaledBracketBumpReal_exponent_reduce (n N s x : ℝ) (hs : 0 < s)
    (hnN : n ≤ N) :
    scaledBracketBumpReal N s x ≤ scaledBracketBumpReal n s x := by sorry
