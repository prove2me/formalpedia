-- Prove2me | Theorems.hex_a7.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_mem_kosPart_iff_251e5e01fa07
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_mem_kosPart_iff_251e5e01fa07
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:01.396531+00:00
-- url     : https://prove2.me/theorems/a70ea586-e06f-581f-84d5-d6ac6a954edb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact mem kos Part iff 251e5e01fa07: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact mem kos Part iff 251e5e01fa07
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact mem kos Part iff 251e5e01fa07 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact mem kos Part iff 251e5e01fa07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L230-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L230-L233

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_mem_kosPart_iff_251e5e01fa07 {α c : K → ℤ} {p n : ℕ} (φ : KosC S ι V R p n) :
    φ ∈ kosPart S ι V R α c p n ↔
      ∀ J I, φ J I ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I.1) (c - (p : ℤ) • α) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«mem_kosPart_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_mem_kosPart_iff_251e5e01fa07
