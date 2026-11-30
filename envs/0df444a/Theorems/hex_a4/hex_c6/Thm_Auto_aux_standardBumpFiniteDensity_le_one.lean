-- Prove2me | Theorems.hex_a4.hex_c6.Thm_Auto_aux_standardBumpFiniteDensity_le_one
-- name    : Auto.aux_standardBumpFiniteDensity_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:42:39.861231+00:00
-- url     : https://prove2.me/theorems/a4c67609-4ac9-5067-b0c7-878edc3e5f7c
-- title:
--   Auto: aux standard Bump Finite Density le one
-- statement:
--   For `Auto.standardBumpProperties`, every finite physical-side
--    density is bounded by one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1320-L1330
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1320-L1330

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

theorem Auto.aux_standardBumpFiniteDensity_le_one (n : ℕ) (x : ℝ) :
    aux_standardBumpFiniteDensity n x ≤ 1 := by sorry
