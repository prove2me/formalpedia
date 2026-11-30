-- Prove2me | Theorems.hex_4b.hex_38.Thm_Auto_aux_continuous_standardBumpFinite
-- name    : Auto.aux_continuous_standardBumpFinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:02:41.334383+00:00
-- url     : https://prove2.me/theorems/4b38a83b-9ad8-5b1f-88d7-593408d332b1
-- title:
--   Auto: aux continuous standard Bump Finite
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_l1Convergence`, this supplies continuity, hence strong measurability, of
--   each finite standard-bump product.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1846-L1852
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1846-L1852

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

theorem Auto.aux_continuous_standardBumpFinite (n : ℕ) :
    Continuous (standardBumpFinite n) := by sorry
