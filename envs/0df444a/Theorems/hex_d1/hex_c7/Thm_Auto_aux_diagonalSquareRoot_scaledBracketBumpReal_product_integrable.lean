-- Prove2me | Theorems.hex_d1.hex_c7.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_product_integrable
-- name    : Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_product_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:16:55.840768+00:00
-- url     : https://prove2.me/theorems/d1c7f406-7f1e-5f39-882e-7056be608602
-- title:
--   Auto: aux diagonal Square Root scaled Bracket Bump Real product integrable
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this supplies integrability of the two-bump majorant used to control
--   the convolution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8318-L8352
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8318-L8352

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

theorem Auto.aux_diagonalSquareRoot_scaledBracketBumpReal_product_integrable (sigma r x : ℝ)
    (hsigma : 0 < sigma) (hr : 0 < r) :
    Integrable (fun y : ℝ =>
      scaledBracketBumpReal 2 sigma (x - y) * scaledBracketBumpReal 2 r y) := by sorry
