-- Prove2me | Theorems.hex_6e.hex_ae.Thm_Auto_aux_standardBumpBaseDensity_nonneg
-- name    : Auto.aux_standardBumpBaseDensity_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:33.129464+00:00
-- url     : https://prove2.me/theorems/6eaec44e-6a6f-59cb-a2f0-6bd32094a412
-- title:
--   Auto: aux standard Bump Base Density nonneg
-- statement:
--   For `Auto.standardBumpProperties`, the base interval density
--    is nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L778-L780
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L778-L780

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

theorem Auto.aux_standardBumpBaseDensity_nonneg (t : ℝ) :
    0 ≤ aux_standardBumpBaseDensity t := by sorry
