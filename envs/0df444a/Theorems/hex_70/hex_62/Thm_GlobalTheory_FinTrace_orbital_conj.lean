-- Prove2me | Theorems.hex_70.hex_62.Thm_GlobalTheory_FinTrace_orbital_conj
-- name    : GlobalTheory.FinTrace.orbital_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:33.306489+00:00
-- url     : https://prove2.me/theorems/706257a1-2cab-56cc-b146-e8814a564901
-- title:
--   Fin Trace: orbital conj
-- statement:
--   The Fin Trace construction uses the orbital conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldedEqOrbitalReps.lean#L173-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldedEqOrbitalReps.lean#L173-L200

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_5b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEquivLocPart
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassFormulaConjugationActionStatement
import Definitions.hex_5c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumLocalParts
import Definitions.hex_0e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldedEqOrbitalReps
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.FinTrace

theorem GlobalTheory.FinTrace.orbital_conj : ∀ (G : Type) [Group G] (Γ K : Subgroup G) (f : G → ℂ), (∀ k ∈ K, ∀ k' ∈ K, ∀ g, f (k * g * k') = f g) →
    ∀ ρ δ : Γ,
    ∑ᶠ q : DoubleCoset.Quotient ((Subgroup.centralizer {((δ * ρ * δ⁻¹ : Γ) : G)} ⊓ Γ : Subgroup G) : Set G) (K : Set G),
        (1 / (Nat.card (GlobalTheory.LKLoc.locPart (Subgroup.centralizer {((δ * ρ * δ⁻¹ : Γ) : G)} ⊓ Γ) K (Quotient.out q)) : ℂ)) *
          f ((Quotient.out q)⁻¹ * ((δ * ρ * δ⁻¹ : Γ) : G) * Quotient.out q) =
      ∑ᶠ q : DoubleCoset.Quotient ((Subgroup.centralizer {(ρ : G)} ⊓ Γ : Subgroup G) : Set G) (K : Set G),
        (1 / (Nat.card (GlobalTheory.LKLoc.locPart (Subgroup.centralizer {(ρ : G)} ⊓ Γ) K (Quotient.out q)) : ℂ)) *
          f ((Quotient.out q)⁻¹ * (ρ : G) * Quotient.out q) := by sorry
