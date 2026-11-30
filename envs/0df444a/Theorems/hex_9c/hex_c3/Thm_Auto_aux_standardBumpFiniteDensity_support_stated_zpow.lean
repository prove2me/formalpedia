-- Prove2me | Theorems.hex_9c.hex_c3.Thm_Auto_aux_standardBumpFiniteDensity_support_stated_zpow
-- name    : Auto.aux_standardBumpFiniteDensity_support_stated_zpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:40.839383+00:00
-- url     : https://prove2.me/theorems/9cc3e19f-1244-4320-b81d-967d55e4fac6
-- title:
--   Auto: aux standard Bump Finite Density support stated zpow
-- statement:
--   For `Auto.standardBumpProperties`, this restates the finite
--    support bound using the
--   manuscript's integer-exponent notation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1401-L1406
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1401-L1406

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

theorem Auto.aux_standardBumpFiniteDensity_support_stated_zpow (n : ℕ) :
    Function.support (aux_standardBumpFiniteDensity n) ⊆
      Set.Icc (-1 + (2 : ℝ) ^ (-(n : ℤ) - 2))
        (1 - (2 : ℝ) ^ (-(n : ℤ) - 2)) := by sorry
