-- Prove2me | Theorems.hex_71.hex_e4.Thm_GlobalTheory_T_fundamental_domain_translate
-- name    : GlobalTheory.T.fundamental_domain_translate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:25:49.13801+00:00
-- url     : https://prove2.me/theorems/71e486f3-e980-4da2-81af-049030f45deb
-- title:
--   T: fundamental domain translate
-- statement:
--   The T construction uses the fundamental domain translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainTranslateStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainTranslateStatement.lean#L7-L8

import Mathlib
import Definitions.hex_09.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainTranslate
import Mathlib
import Definitions.hex_50.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainTranslateStatement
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

theorem GlobalTheory.T.fundamental_domain_translate : ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (Q : Subgroup G) (𝓓 : Set G) (m : G), IsFundamentalDomain Q 𝓓 μ → IsFundamentalDomain (Q.map (MulAut.conj m⁻¹).toMonoidHom) ((fun g => m⁻¹ * g) '' 𝓓) μ ∧ ∀ φ : G → ENNReal, ∫⁻ g in 𝓓, φ (m⁻¹ * g) ∂μ = ∫⁻ g in (fun g => m⁻¹ * g) '' 𝓓, φ g ∂μ := by sorry
