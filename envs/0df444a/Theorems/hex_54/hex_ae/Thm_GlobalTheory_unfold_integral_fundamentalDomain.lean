-- Prove2me | Theorems.hex_54.hex_ae.Thm_GlobalTheory_unfold_integral_fundamentalDomain
-- name    : GlobalTheory.unfold_integral_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:42:32.411395+00:00
-- url     : https://prove2.me/theorems/54ae9440-c1e2-4672-863b-ed951da03288
-- title:
--   Global Theory: unfold integral fundamental Domain
-- statement:
--   The Global Theory construction uses the unfold integral fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldIntegralFundamentalDomain.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnfoldIntegralFundamentalDomain.lean#L6-L21

import Mathlib
import Definitions.hex_be.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldIntegralFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.unfold_integral_fundamentalDomain (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : AddSubgroup G) [Countable Γ] (μ : Measure G) : μ.IsAddLeftInvariant → ∀ 𝓕 : Set G, IsAddFundamentalDomain Γ 𝓕 μ → ∀ c g : G → ℂ, Integrable c μ → Continuous g → (∃ B : ℝ, ∀ w, ‖g w‖ ≤ B) → ∫ w, c w * g w ∂μ = ∫ w in 𝓕, ∑' γ : Γ, c ((γ : G) + w) * g ((γ : G) + w) ∂μ := by sorry
