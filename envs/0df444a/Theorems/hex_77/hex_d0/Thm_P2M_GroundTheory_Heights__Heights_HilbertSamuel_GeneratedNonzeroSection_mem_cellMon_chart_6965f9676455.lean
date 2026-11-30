-- Prove2me | Theorems.hex_77.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_cellMon_chart_6965f9676455
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_cellMon_chart_6965f9676455
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:19.518752+00:00
-- url     : https://prove2.me/theorems/77d005d8-b6f4-514e-a263-f8747927d8be
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section mem cell Mon chart 6965f9676455: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section mem cell Mon
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section mem cell Mon chart 6965f9676455 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section mem cell Mon chart 6965f9676455 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L410-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L410-L427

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_cellMon_chart_6965f9676455 {c : ∀ k, ι k} {t : MRingOver ℚ ι} (ht : t ∈ KH.cellMon ℚ (chartCell c).1) :
    ∃ e : K → ℕ, t = ∏ k, X ⟨k, c k⟩ ^ e k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«mem_cellMon_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_mem_cellMon_chart_6965f9676455
