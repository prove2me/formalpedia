-- Prove2me | Theorems.hex_ad.hex_f9.Thm_GlobalTheory_T_eq_zero_of_ae_zero_on_fundamentalDomain
-- name    : GlobalTheory.T.eq_zero_of_ae_zero_on_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:04:21.064037+00:00
-- url     : https://prove2.me/theorems/adf91998-e1dc-5c2c-a496-65d7a8e43500
-- title:
--   T: eq zero of ae zero on fundamental Domain
-- statement:
--   The T construction uses the eq zero of ae zero on fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfAeFundamentalDomainOfLeftInvariantStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfAeFundamentalDomainOfLeftInvariantStatement.lean#L5-L6

import Mathlib
import Definitions.hex_1a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfAeFundamentalDomainOfLeftInvariant
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfAeFundamentalDomainOfLeftInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_ae_zero_on_fundamentalDomain : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsHaarMeasure] (𝓕 : Set G), IsFundamentalDomain Γ 𝓕 μ → ∀ F : G → ℂ, Continuous F → (∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) → (∀ᵐ x ∂(μ.restrict 𝓕), F x = 0) → ∀ x, F x = 0 := by sorry
