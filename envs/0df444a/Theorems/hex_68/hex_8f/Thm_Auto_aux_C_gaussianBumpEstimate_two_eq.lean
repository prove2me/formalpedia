-- Prove2me | Theorems.hex_68.hex_8f.Thm_Auto_aux_C_gaussianBumpEstimate_two_eq
-- name    : Auto.aux_C_gaussianBumpEstimate_two_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:57:09.031859+00:00
-- url     : https://prove2.me/theorems/688f1704-1984-5e92-9777-3ef70e7c82a3
-- title:
--   Auto: aux C gaussian Bump Estimate two eq
-- statement:
--   The Auto construction uses the aux C gaussian Bump Estimate two eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11113-L11120
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11113-L11120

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

theorem Auto.aux_C_gaussianBumpEstimate_two_eq :
    C_gaussianBumpEstimate 2 = Real.exp Real.pi *
      (1 + 3 * (2 * Real.pi)⁻¹ + (4 * Real.pi ^ 2)⁻¹) := by sorry
