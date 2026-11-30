-- Prove2me | Theorems.hex_89.hex_a4.Thm_Auto_aux_standardBump_differenceQuotient_hasDerivAt
-- name    : Auto.aux_standardBump_differenceQuotient_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:56.755539+00:00
-- url     : https://prove2.me/theorems/89a4f85f-c106-57e6-87cd-bf6d019faa3a
-- title:
--   Auto: aux standard Bump difference Quotient has Deriv At
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, this
--   differentiates a symmetric difference quotient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2386-L2397
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2386-L2397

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

theorem Auto.aux_standardBump_differenceQuotient_hasDerivAt
    (f f' : ℝ → ℝ) (rho x : ℝ) (hderiv : ∀ z, HasDerivAt f (f' z) z) :
    HasDerivAt
      (fun y : ℝ => (f (y + rho) - f (y - rho)) / (2 * rho))
      ((f' (x + rho) - f' (x - rho)) / (2 * rho)) x := by sorry
