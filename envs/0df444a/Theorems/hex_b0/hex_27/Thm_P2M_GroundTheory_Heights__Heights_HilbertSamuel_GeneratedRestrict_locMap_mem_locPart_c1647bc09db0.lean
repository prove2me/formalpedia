-- Prove2me | Theorems.hex_b0.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mem_locPart_c1647bc09db0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mem_locPart_c1647bc09db0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:31.335495+00:00
-- url     : https://prove2.me/theorems/b027fecd-b199-5860-b95a-97ad50bd80ba
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map mem loc Part c1647bc09db0: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map mem loc Part c164
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map mem loc Part c1647bc09db0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map mem loc Part c1647bc09db0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L101-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L101-L112

import Mathlib
import Definitions.hex_f6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedRestrict
import Definitions.hex_7c.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedRestrict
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedRestrict
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V W : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mem_locPart_c1647bc09db0 (hVW : V ≤ W) (T : Submonoid (MRingOver S ι)) {c : K → ℤ}
    {x : LocalizedModule T (MRingOver S ι ⧸ V)} (hx : x ∈ KH.locPart ι (KH.quotPart S V) T c) :
    locMap T (quotMap hVW) x ∈ KH.locPart ι (KH.quotPart S W) T c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedRestrict».«locMap_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mem_locPart_c1647bc09db0
