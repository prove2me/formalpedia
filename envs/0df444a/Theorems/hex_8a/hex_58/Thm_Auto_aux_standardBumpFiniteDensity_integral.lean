-- Prove2me | Theorems.hex_8a.hex_58.Thm_Auto_aux_standardBumpFiniteDensity_integral
-- name    : Auto.aux_standardBumpFiniteDensity_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:13.623442+00:00
-- url     : https://prove2.me/theorems/8a58296b-2319-5672-b502-52f7be1f28de
-- title:
--   Auto: aux standard Bump Finite Density integral
-- statement:
--   For `Auto.standardBumpProperties`, every finite physical-side
--    density has the base mass.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1293-L1301
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1293-L1301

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

theorem Auto.aux_standardBumpFiniteDensity_integral (n : ℕ) :
    ∫ x : ℝ, aux_standardBumpFiniteDensity n x = 3 / 2 := by sorry
