-- Prove2me | Theorems.hex_d0.hex_09.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoSlotNat_distance_bound
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoSlotNat_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:25.476318+00:00
-- url     : https://prove2.me/theorems/d009a609-4e44-5875-9984-ecfa9ae0aa7f
-- title:
--   Scratch Case2 Witness: case Two Slot Nat distance bound
-- statement:
--   The Scratch Case2 Witness construction uses the case Two Slot Nat distance bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10307-L10319
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10307-L10319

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
open Auto.aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoSlotNat_distance_bound {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (h : ℕ)
    (hlam : WithinSequenceDistance (γ.scales i 1) lam (geometricDelta γ + h)) (b : ℕ) :
    sequencePairDistance (caseTwoSlotNat γ i lam b).1 ≤
      ((2 * (geometricDelta γ + h) : ℕ) : WithTop ℕ) := by sorry
