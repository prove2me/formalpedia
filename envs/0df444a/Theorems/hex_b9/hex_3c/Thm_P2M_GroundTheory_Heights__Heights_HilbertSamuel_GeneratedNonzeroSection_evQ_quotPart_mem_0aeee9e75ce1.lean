-- Prove2me | Theorems.hex_b9.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evQ_quotPart_mem_0aeee9e75ce1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evQ_quotPart_mem_0aeee9e75ce1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:22.119556+00:00
-- url     : https://prove2.me/theorems/b93ca5ec-690a-5e25-90a1-5f90cb80b1ec
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev Q quot Part mem 0aeee9e75ce1: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev Q quot Par
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev Q quot Part mem 0aeee9e75ce1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev Q quot Part mem 0aeee9e75ce1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L394-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L394-L408

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evQ_quotPart_mem_0aeee9e75ce1 (c : ∀ k, ι k) {e : K → ℤ} {m : MRingOver ℚ ι ⧸ KH.genIdeal y}
    (hm : m ∈ KH.quotPart ℚ (KH.genIdeal y) e) : evQ y m * ∏ k, y ⟨k, c k⟩ ^ (-e k) ∈ ratChart y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«evQ_quotPart_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_evQ_quotPart_mem_0aeee9e75ce1
