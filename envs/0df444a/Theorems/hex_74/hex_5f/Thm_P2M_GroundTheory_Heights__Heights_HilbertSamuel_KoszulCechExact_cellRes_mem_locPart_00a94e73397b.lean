-- Prove2me | Theorems.hex_74.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_cellRes_mem_locPart_00a94e73397b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_cellRes_mem_locPart_00a94e73397b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:13.498959+00:00
-- url     : https://prove2.me/theorems/745feaa5-d750-596f-8d4b-345bb89dcf0d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact cell Res mem loc Part 00a94e73397b: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact cell Res mem loc Part 00a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact cell Res mem loc Part 00a94e73397b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact cell Res mem loc Part 00a94e73397b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L192-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L192-L209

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_cellRes_mem_locPart_00a94e73397b {J I : ∀ k, Finset (ι k)} (h : KH.cellMon S J ≤ KH.cellMon S I) {c : K → ℤ}
    {x : LocalizedModule (KH.cellMon S J) (MRingOver S ι ⧸ V)}
    (hx : x ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S J) c) :
    KH.cellRes S _ J I x ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«cellRes_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_cellRes_mem_locPart_00a94e73397b
