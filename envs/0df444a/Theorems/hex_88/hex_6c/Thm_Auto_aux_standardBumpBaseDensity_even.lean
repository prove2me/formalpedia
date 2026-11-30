-- Prove2me | Theorems.hex_88.hex_6c.Thm_Auto_aux_standardBumpBaseDensity_even
-- name    : Auto.aux_standardBumpBaseDensity_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:59.645797+00:00
-- url     : https://prove2.me/theorems/886cbc8a-46f0-43e9-8f3e-e8110ce50ef5
-- title:
--   Auto: aux standard Bump Base Density even
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this records the symmetry of the initial interval
--   density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2763-L2769
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2763-L2769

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

theorem Auto.aux_standardBumpBaseDensity_even (x : ℝ) :
    aux_standardBumpBaseDensity (-x) = aux_standardBumpBaseDensity x := by sorry
