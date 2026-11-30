-- Prove2me | Theorems.hex_6b.hex_47.Thm_GlobalTheory_FinTrace_unfolded_eq_orbital_reps
-- name    : GlobalTheory.FinTrace.unfolded_eq_orbital_reps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:29:09.879615+00:00
-- url     : https://prove2.me/theorems/6b473502-a89d-5317-a655-d93e04908834
-- title:
--   Fin Trace: unfolded eq orbital reps
-- statement:
--   The Fin Trace construction uses the unfolded eq orbital reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldedEqOrbitalReps.lean#L202-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldedEqOrbitalReps.lean#L202-L249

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

theorem GlobalTheory.FinTrace.unfolded_eq_orbital_reps : ∀ (G : Type) [Group G] (Γ K : Subgroup G) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ξ : Representation ℂ Γ W),
  Finite (DoubleCoset.Quotient (Γ : Set G) (K : Set G)) → (∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x)) →
  ∀ f : G → ℂ, (∀ k ∈ K, ∀ k' ∈ K, ∀ g, f (k * g * k') = f g) → (Function.support (fun q : G ⧸ K => f q.out)).Finite →
  ∀ R : Set Γ, (∀ γ : Γ, ∃! ρ, ρ ∈ R ∧ IsConj γ ρ) →
  ∑ᶠ q : DoubleCoset.Quotient (Γ : Set G) (K : Set G),
    (1 / (Nat.card (GlobalTheory.LKLoc.locPart Γ K q.out) : ℂ)) * ∑ᶠ γ : Γ, f (q.out⁻¹ * γ * q.out) * LinearMap.trace ℂ W (ξ γ)
  = ∑ᶠ ρ ∈ R, LinearMap.trace ℂ W (ξ ρ) *
      ∑ᶠ q : DoubleCoset.Quotient ((Subgroup.centralizer {(ρ : G)} ⊓ Γ : Subgroup G) : Set G) (K : Set G),
        (1 / (Nat.card (GlobalTheory.LKLoc.locPart (Subgroup.centralizer {(ρ : G)} ⊓ Γ) K q.out) : ℂ)) * f (q.out⁻¹ * ρ * q.out) := by sorry
