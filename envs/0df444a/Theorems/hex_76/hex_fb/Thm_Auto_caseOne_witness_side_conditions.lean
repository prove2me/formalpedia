-- Prove2me | Theorems.hex_76.hex_fb.Thm_Auto_caseOne_witness_side_conditions
-- name    : Auto.caseOne_witness_side_conditions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:56:47.508073+00:00
-- url     : https://prove2.me/theorems/76fb176a-c392-5b95-b9dd-16eb53d7650f
-- title:
--   Auto: case One witness side conditions
-- statement:
--   The first three fields of the case-one Gaussian-domination witness, ready to be paired
--   with the analytic estimate and Gaussian-series convergence proofs.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5439-L5452
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5439-L5452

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

theorem Auto.caseOne_witness_side_conditions {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hpositive : 0 < ι.1.1) :
    caseOneB.card ≤ C_gaussianDominationCombinedCard ∧
      (∀ b ∈ caseOneB, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
        SpacedSequence (caseOneScales γ ι i b m r)) ∧
      (∀ b ∈ caseOneB, ∀ m : Fin 2 → ℕ,
        sequencePairDistance (caseOneScales γ ι i b m) ≤
          (C_gaussianDominationCombinedDistance : WithTop ℕ) *
            ((geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m : ℕ) : WithTop ℕ)) := by sorry
