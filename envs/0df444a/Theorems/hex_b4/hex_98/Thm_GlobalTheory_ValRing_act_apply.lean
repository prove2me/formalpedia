-- Prove2me | Theorems.hex_b4.hex_98.Thm_GlobalTheory_ValRing_act_apply
-- name    : GlobalTheory.ValRing.act_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:17:54.710488+00:00
-- url     : https://prove2.me/theorems/b498884a-e36a-53cf-ba55-231da4f1164b
-- title:
--   Val Ring: act apply
-- statement:
--   The Val Ring construction uses the act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingModel.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingModel.lean#L75-L79

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [Field K] (O : ValuationSubring K) {Γ : Type} [Group Γ] {n : ℕ}

theorem GlobalTheory.ValRing.act_apply (ρ : Γ →* GL (Fin n) K) (S : Finset Γ)
    (hS : ∀ g, ∃ s ∈ S, ∀ i j, ((ρ (s⁻¹ * g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j ∈ O)
    (δ : Γ) (x : lat O ρ S) :
    ((act O ρ S hS δ x : lat O ρ S) : Fin n → K) =
      ((ρ δ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ (x : Fin n → K) := by sorry
