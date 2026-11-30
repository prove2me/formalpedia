-- Prove2me | Theorems.hex_8d.hex_88.Thm_Auto_aux_continuous_standardBumpFiniteDensity_one
-- name    : Auto.aux_continuous_standardBumpFiniteDensity_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:39:14.948136+00:00
-- url     : https://prove2.me/theorems/8d88b7a9-5585-5b9a-8625-eaa98b91744d
-- title:
--   Auto: aux continuous standard Bump Finite Density one
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this proves continuity of the first nontrivial finite
--   physical-side density by dominated convergence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2277-L2336
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2277-L2336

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

theorem Auto.aux_continuous_standardBumpFiniteDensity_one :
    Continuous (aux_standardBumpFiniteDensity 1) := by sorry
