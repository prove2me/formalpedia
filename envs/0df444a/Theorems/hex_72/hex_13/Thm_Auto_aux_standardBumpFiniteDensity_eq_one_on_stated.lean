-- Prove2me | Theorems.hex_72.hex_13.Thm_Auto_aux_standardBumpFiniteDensity_eq_one_on_stated
-- name    : Auto.aux_standardBumpFiniteDensity_eq_one_on_stated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:42.658986+00:00
-- url     : https://prove2.me/theorems/7213c8f1-2c4e-5739-82c1-2c207f646989
-- title:
--   Auto: aux standard Bump Finite Density eq one on stated
-- statement:
--   For `Auto.standardBumpProperties`, this is the finite plateau
--    bound in the manuscript's
--   explicit endpoint form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1388-L1394
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1388-L1394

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

theorem Auto.aux_standardBumpFiniteDensity_eq_one_on_stated (n : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-(1 / 2 : ℝ) - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)
      (1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)) :
    aux_standardBumpFiniteDensity n x = 1 := by sorry
