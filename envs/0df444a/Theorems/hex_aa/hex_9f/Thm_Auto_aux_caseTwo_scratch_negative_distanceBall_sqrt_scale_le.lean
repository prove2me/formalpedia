-- Prove2me | Theorems.hex_aa.hex_9f.Thm_Auto_aux_caseTwo_scratch_negative_distanceBall_sqrt_scale_le
-- name    : Auto.aux_caseTwo.scratch_negative_distanceBall_sqrt_scale_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:17:40.916815+00:00
-- url     : https://prove2.me/theorems/aa9fc468-0932-5fd6-9ca7-4e23a97c1cae
-- title:
--   aux case Two: scratch negative distance Ball sqrt scale le
-- statement:
--   The aux case Two construction uses the scratch negative distance Ball sqrt scale le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9873-L9903
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9873-L9903

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_negative_distanceBall_sqrt_scale_le
    {a b : ℤ → ℝ} (ha : SpacedSequence a) {d : ℕ}
    (hb : b ∈ sequenceDistanceBall a (d : WithTop ℕ))
    (h : ℤ) (hh : h < 0) (j : ℤ) :
    Real.sqrt 2 * ((2 : ℝ) ^ (h + 1) * a (j - (d : ℤ) - 1)) ≤ b j := by sorry
