-- Prove2me | Theorems.hex_a1.hex_6a.Thm_Auto_aux_standardBumpIntervalDensity_integral_one
-- name    : Auto.aux_standardBumpIntervalDensity_integral_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:34.514065+00:00
-- url     : https://prove2.me/theorems/a16a2eec-455b-518e-aef5-43cc71e5d09b
-- title:
--   Auto: aux standard Bump Interval Density integral one
-- statement:
--   For `Auto.standardBumpProperties`, a positive-radius interval
--    density has mass one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L852-L863
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L852-L863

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

theorem Auto.aux_standardBumpIntervalDensity_integral_one (r : ℝ) (hr : 0 < r) :
    ∫ t : ℝ, aux_standardBumpIntervalDensity r t = 1 := by sorry
