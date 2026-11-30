-- Prove2me | Theorems.hex_61.hex_85.Thm_Auto_aux_standardBumpFiniteDensity_support_stated
-- name    : Auto.aux_standardBumpFiniteDensity_support_stated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:37.547057+00:00
-- url     : https://prove2.me/theorems/6185a1a8-d689-51e8-8c6b-5a1a8153f498
-- title:
--   Auto: aux standard Bump Finite Density support stated
-- statement:
--   For `Auto.standardBumpProperties`, this is the finite support
--    bound in the manuscript's
--   explicit endpoint form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1374-L1381
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1374-L1381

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

theorem Auto.aux_standardBumpFiniteDensity_support_stated (n : ℕ) :
    Function.support (aux_standardBumpFiniteDensity n) ⊆
      Set.Icc (-1 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)
        (1 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by sorry
