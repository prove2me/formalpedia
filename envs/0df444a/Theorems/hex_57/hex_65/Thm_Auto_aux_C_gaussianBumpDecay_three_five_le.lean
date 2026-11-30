-- Prove2me | Theorems.hex_57.hex_65.Thm_Auto_aux_C_gaussianBumpDecay_three_five_le
-- name    : Auto.aux_C_gaussianBumpDecay_three_five_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:03:18.248824+00:00
-- url     : https://prove2.me/theorems/5765a90b-4719-5c1a-bcd9-7481904ad006
-- title:
--   Auto: aux C gaussian Bump Decay three five le
-- statement:
--   The Auto construction uses the aux C gaussian Bump Decay three five le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12403-L12427
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12403-L12427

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

theorem Auto.aux_C_gaussianBumpDecay_three_five_le :
    C_gaussianBumpDecay 3 5 ≤ 5690880 := by sorry
