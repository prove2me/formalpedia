-- Prove2me | Theorems.hex_d1.hex_c1.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBump_two_le_quadratic
-- name    : Auto.aux_diagonalSquareRoot_scaledBracketBump_two_le_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:03.491751+00:00
-- url     : https://prove2.me/theorems/d1c1505d-4b92-53c7-8d07-563c4ed2b20f
-- title:
--   Auto: aux diagonal Square Root scaled Bracket Bump two le quadratic
-- statement:
--   For `Auto.diagonalSquareRoot` and `diagonalSquareRoot_memW0`,
--    this puts a
--   quadratic scaled bracket bump under an integrable unscaled quadratic majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8677-L8700
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8677-L8700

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

theorem Auto.aux_diagonalSquareRoot_scaledBracketBump_two_le_quadratic (t x : ℝ) (ht : 0 < t) :
    scaledBracketBump 2 t x ≤ (t⁻¹ + t) * (1 + x ^ 2)⁻¹ := by sorry
