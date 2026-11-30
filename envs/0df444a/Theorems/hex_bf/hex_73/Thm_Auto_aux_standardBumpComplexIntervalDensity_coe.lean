-- Prove2me | Theorems.hex_bf.hex_73.Thm_Auto_aux_standardBumpComplexIntervalDensity_coe
-- name    : Auto.aux_standardBumpComplexIntervalDensity_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:37:30.594123+00:00
-- url     : https://prove2.me/theorems/bf7356d1-d77d-4e61-9177-2a1de162c7b8
-- title:
--   Auto: aux standard Bump Complex Interval Density coe
-- statement:
--   For `Auto.standardBumpProperties`, this identifies the
--    normalized complex interval
--   density with the complexification of its real counterpart.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1605-L1610
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1605-L1610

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

theorem Auto.aux_standardBumpComplexIntervalDensity_coe (r t : ℝ) :
    (2 * r : ℂ)⁻¹ * aux_standardBumpComplexIntervalIndicator r t =
      (aux_standardBumpIntervalDensity r t : ℂ) := by sorry
