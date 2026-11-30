-- Prove2me | Theorems.hex_57.hex_69.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_le_inv
-- name    : Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_two_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:21.033872+00:00
-- url     : https://prove2.me/theorems/5769cac2-6007-4c67-afbf-7397d37e816e
-- title:
--   Auto: aux diagonal Square Root scaled Bracket Bump Real two le inv
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this supplies an elementary integrable majorant for a scaled
--   two-bump profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8305-L8311
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8305-L8311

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

theorem Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_two_le_inv (s x : ℝ) (hs : 0 < s) :
    scaledBracketBumpReal 2 s x ≤ s⁻¹ := by sorry
