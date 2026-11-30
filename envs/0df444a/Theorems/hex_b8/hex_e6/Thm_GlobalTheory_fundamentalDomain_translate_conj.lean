-- Prove2me | Theorems.hex_b8.hex_e6.Thm_GlobalTheory_fundamentalDomain_translate_conj
-- name    : GlobalTheory.fundamentalDomain_translate_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:39.828909+00:00
-- url     : https://prove2.me/theorems/b8e68b7e-3a2b-549f-a629-43694c52bd4d
-- title:
--   Global Theory: fundamental Domain translate conj
-- statement:
--   The Global Theory construction uses the fundamental Domain translate conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainTranslate.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainTranslate.lean#L5-L23

import Mathlib
import Definitions.hex_09.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory

theorem GlobalTheory.fundamentalDomain_translate_conj {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (Q : Subgroup G) (𝓓 : Set G) (m : G) : IsFundamentalDomain Q 𝓓 μ → IsFundamentalDomain (Q.map (MulAut.conj m⁻¹).toMonoidHom) ((fun g => m⁻¹ * g) '' 𝓓) μ ∧ ∀ φ : G → ENNReal, ∫⁻ g in 𝓓, φ (m⁻¹ * g) ∂μ = ∫⁻ g in (fun g => m⁻¹ * g) '' 𝓓, φ g ∂μ := by sorry
