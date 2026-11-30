-- Prove2me | Theorems.hex_b9.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_one_mul_mem_locPart_5f572428f9d9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_one_mul_mem_locPart_5f572428f9d9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:11.501148+00:00
-- url     : https://prove2.me/theorems/b91b6b51-e22a-5a15-8e4c-5eb67e7f181e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact one mul mem loc Part 5f572428f9d9: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact one mul mem loc Part 5f5724
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact one mul mem loc Part 5f572428f9d9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Exact one mul mem loc Part 5f572428f9d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L218-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean#L218-L222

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_one_mul_mem_locPart_5f572428f9d9 {T : Submonoid (MRingOver S ι)} {c : K → ℤ}
    {x : LocalizedModule T (MRingOver S ι ⧸ V)} (hx : x ∈ KH.locPart ι (KH.quotPart S V) T c) :
    (1 : LocalizedModule T (MRingOver S ι ⧸ V)) * x ∈ KH.locPart ι (KH.quotPart S V) T c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechExact».«one_mul_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_one_mul_mem_locPart_5f572428f9d9
