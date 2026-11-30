-- Prove2me | Theorems.hex_ad.hex_23.Thm_Auto_aux_standardBumpComplexFiniteDensity_integrable
-- name    : Auto.aux_standardBumpComplexFiniteDensity_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:48.077632+00:00
-- url     : https://prove2.me/theorems/ad237ad0-a4ec-4b4a-bbae-ce2885863a9f
-- title:
--   Auto: aux standard Bump Complex Finite Density integrable
-- statement:
--   For `Auto.standardBumpProperties`, every complex finite
--    physical-side convolution is
--   integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1566-L1573
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1566-L1573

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

theorem Auto.aux_standardBumpComplexFiniteDensity_integrable (n : ℕ) :
    Integrable (aux_standardBumpComplexFiniteDensity n) := by sorry
