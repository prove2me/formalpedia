-- Prove2me | Theorems.hex_92.hex_19.Thm_Auto_aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
-- name    : Auto.aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:57:21.972952+00:00
-- url     : https://prove2.me/theorems/92193815-ba05-4cc5-b118-d2efec6eb76b
-- title:
--   Auto: aux derivative Diagonal Square Root scaled Bracket Bump two le inv
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this bounds a quadratic scaled bracket bump by its
--   inverse scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8952-L8955
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8952-L8955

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

theorem Auto.aux_derivativeDiagonalSquareRoot_scaledBracketBump_two_le_inv {t x : ℝ}
    (ht : 0 < t) : scaledBracketBump 2 t x ≤ t⁻¹ := by sorry
