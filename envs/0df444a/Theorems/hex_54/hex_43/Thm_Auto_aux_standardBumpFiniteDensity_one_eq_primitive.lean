-- Prove2me | Theorems.hex_54.hex_43.Thm_Auto_aux_standardBumpFiniteDensity_one_eq_primitive
-- name    : Auto.aux_standardBumpFiniteDensity_one_eq_primitive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:13.31653+00:00
-- url     : https://prove2.me/theorems/5443de4e-0825-4a19-bb63-49bb02daab84
-- title:
--   Auto: aux standard Bump Finite Density one eq primitive
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, this is the
--   primitive representation of the first finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1062-L1105
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1062-L1105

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

theorem Auto.aux_standardBumpFiniteDensity_one_eq_primitive (x : ℝ) :
    aux_standardBumpFiniteDensity 1 x = (2 * aux_standardBumpRadius 0)⁻¹ *
      ((∫ t : ℝ in 0..x + aux_standardBumpRadius 0, aux_standardBumpBaseDensity t) -
        ∫ t : ℝ in 0..x - aux_standardBumpRadius 0, aux_standardBumpBaseDensity t) := by sorry
