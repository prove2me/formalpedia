-- Prove2me | Theorems.hex_4d.hex_b3.Thm_Auto_aux_standardBumpFiniteDensity_eq_one_on
-- name    : Auto.aux_standardBumpFiniteDensity_eq_one_on
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:18.693335+00:00
-- url     : https://prove2.me/theorems/4db32494-0b28-432c-8875-611754350074
-- title:
--   Auto: aux standard Bump Finite Density eq one on
-- statement:
--   For `Auto.standardBumpProperties`, this tracks the plateau of
--    each finite physical-side
--   density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1337-L1367
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1337-L1367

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

theorem Auto.aux_standardBumpFiniteDensity_eq_one_on (n : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-(3 / 4 : ℝ) + aux_standardBumpRadiusSum n)
      (3 / 4 - aux_standardBumpRadiusSum n)) :
    aux_standardBumpFiniteDensity n x = 1 := by sorry
