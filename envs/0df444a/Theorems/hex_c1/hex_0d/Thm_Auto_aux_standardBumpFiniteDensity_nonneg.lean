-- Prove2me | Theorems.hex_c1.hex_0d.Thm_Auto_aux_standardBumpFiniteDensity_nonneg
-- name    : Auto.aux_standardBumpFiniteDensity_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:02.176661+00:00
-- url     : https://prove2.me/theorems/c10d9001-95fb-5f14-ba89-998d71609032
-- title:
--   Auto: aux standard Bump Finite Density nonneg
-- statement:
--   For `Auto.standardBumpProperties`, every finite physical-side
--    density is nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1307-L1314
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1307-L1314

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

theorem Auto.aux_standardBumpFiniteDensity_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ aux_standardBumpFiniteDensity n x := by sorry
