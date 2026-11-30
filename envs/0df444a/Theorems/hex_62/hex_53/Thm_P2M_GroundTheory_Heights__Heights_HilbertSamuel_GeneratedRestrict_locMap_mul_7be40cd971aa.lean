-- Prove2me | Theorems.hex_62.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mul_7be40cd971aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mul_7be40cd971aa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:23.842137+00:00
-- url     : https://prove2.me/theorems/62538d18-11b6-56af-9c0a-80d2f89dfe77
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map mul 7be40cd971aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map mul 7be40cd971aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map mul 7be40cd971aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map mul 7be40cd971aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L63-L69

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mul_7be40cd971aa (hVW : V ≤ W) (T : Submonoid (MRingOver S ι)) (x y : LocalizedModule T (MRingOver S ι ⧸ V)) :
    locMap T (quotMap hVW) (x * y) = locMap T (quotMap hVW) x * locMap T (quotMap hVW) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedRestrict».«locMap_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_mul_7be40cd971aa
