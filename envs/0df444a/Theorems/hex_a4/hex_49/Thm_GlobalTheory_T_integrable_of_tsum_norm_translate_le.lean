-- Prove2me | Theorems.hex_a4.hex_49.Thm_GlobalTheory_T_integrable_of_tsum_norm_translate_le
-- name    : GlobalTheory.T.integrable_of_tsum_norm_translate_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:54.184249+00:00
-- url     : https://prove2.me/theorems/a44958fe-5e5c-537d-a363-c5c4b455fae5
-- title:
--   T: integrable of tsum norm translate le
-- statement:
--   The T construction uses the integrable of tsum norm translate le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableOfTsumTranslateNormLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableOfTsumTranslateNormLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfTsumTranslateNormLe
import Mathlib
import Definitions.hex_f2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfTsumTranslateNormLeStatement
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

theorem GlobalTheory.T.integrable_of_tsum_norm_translate_le : ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : AddSubgroup G) [Countable Γ] (μ : Measure G), μ.IsAddLeftInvariant → ∀ 𝓕 : Set G, IsAddFundamentalDomain Γ 𝓕 μ → μ 𝓕 < ⊤ → ∀ c : G → ℂ, Continuous c → ∀ C : ℝ, (∀ w : G, Summable (fun γ : Γ => ‖c ((γ : G) + w)‖) ∧ ∑' γ : Γ, ‖c ((γ : G) + w)‖ ≤ C) → Integrable c μ := by sorry
