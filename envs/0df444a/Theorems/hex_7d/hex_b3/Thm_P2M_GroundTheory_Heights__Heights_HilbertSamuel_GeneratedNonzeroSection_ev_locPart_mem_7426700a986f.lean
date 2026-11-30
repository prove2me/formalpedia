-- Prove2me | Theorems.hex_7d.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_ev_locPart_mem_7426700a986f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_ev_locPart_mem_7426700a986f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:05.31823+00:00
-- url     : https://prove2.me/theorems/7db36647-28c6-5f82-b981-9a94710848a4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev loc Part mem 7426700a986f: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev loc Part mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev loc Part mem 7426700a986f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section ev loc Part mem 7426700a986f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L445-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L445-L471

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_ev_locPart_mem_7426700a986f (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {n : K → ℤ}
    {x : LocalizedModule (KH.cellMon ℚ (chartCell c).1) (MRingOver ℚ ι ⧸ KH.genIdeal y)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (KH.genIdeal y)) (KH.cellMon ℚ (chartCell c).1) n) :
    evHom y _ (nonzeroOn_chart y hc) x * ∏ k, y ⟨k, c k⟩ ^ (-n k) ∈ ratChart y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«ev_locPart_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_ev_locPart_mem_7426700a986f
