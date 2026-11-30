-- Prove2me | Theorems.hex_bd.hex_23.Thm_Auto_aux_C_gaussianBumpEstimate_three_eq
-- name    : Auto.aux_C_gaussianBumpEstimate_three_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:41.901643+00:00
-- url     : https://prove2.me/theorems/bd23c640-3665-4dab-9ed2-9c5d080bee4e
-- title:
--   Auto: aux C gaussian Bump Estimate three eq
-- statement:
--   The Auto construction uses the aux C gaussian Bump Estimate three eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11122-L11129
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11122-L11129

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

theorem Auto.aux_C_gaussianBumpEstimate_three_eq :
    C_gaussianBumpEstimate 3 = Real.exp Real.pi *
      (1 + 3 * Real.pi⁻¹ + 3 * (2 * Real.pi ^ 2)⁻¹ + (8 * Real.pi ^ 3)⁻¹) := by sorry
