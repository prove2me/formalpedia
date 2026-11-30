-- Prove2me | Theorems.hex_b6.hex_e8.Thm_GlobalTheory_ValRing_conj
-- name    : GlobalTheory.ValRing.conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:18:31.830267+00:00
-- url     : https://prove2.me/theorems/b6e85286-777b-5597-a821-ce5341ddd13d
-- title:
--   Val Ring: conj
-- statement:
--   The Val Ring construction uses the conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingModel.lean#L125-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingModel.lean#L125-L164

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.ValRing.conj (ρ : Γ →* GL (Fin n) K) (S : Finset Γ)
    (hS : ∀ g, ∃ s ∈ S, ∀ i j, ((ρ (s⁻¹ * g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j ∈ O)
    (h1 : (1 : Γ) ∈ S) :
    ∃ (ρ0 : Γ →* GL (Fin n) O) (P : GL (Fin n) K), ∀ g,
      ((ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (P : Matrix (Fin n) (Fin n) K) * ((ρ0 g : GL (Fin n) O) : Matrix (Fin n) (Fin n) O).map (algebraMap O K) *
          ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by sorry
