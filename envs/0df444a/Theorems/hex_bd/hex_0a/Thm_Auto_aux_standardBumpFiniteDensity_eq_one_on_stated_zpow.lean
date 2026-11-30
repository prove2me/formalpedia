-- Prove2me | Theorems.hex_bd.hex_0a.Thm_Auto_aux_standardBumpFiniteDensity_eq_one_on_stated_zpow
-- name    : Auto.aux_standardBumpFiniteDensity_eq_one_on_stated_zpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:54.818891+00:00
-- url     : https://prove2.me/theorems/bd0a1d7d-9fff-581b-b103-ae785311b8e3
-- title:
--   Auto: aux standard Bump Finite Density eq one on stated zpow
-- statement:
--   For `Auto.standardBumpProperties`, this restates the finite
--    plateau bound using the
--   manuscript's integer-exponent notation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1413-L1418
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1413-L1418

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

theorem Auto.aux_standardBumpFiniteDensity_eq_one_on_stated_zpow (n : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-(1 / 2 : ℝ) - (2 : ℝ) ^ (-(n : ℤ) - 2))
      (1 / 2 + (2 : ℝ) ^ (-(n : ℤ) - 2))) :
    aux_standardBumpFiniteDensity n x = 1 := by sorry
