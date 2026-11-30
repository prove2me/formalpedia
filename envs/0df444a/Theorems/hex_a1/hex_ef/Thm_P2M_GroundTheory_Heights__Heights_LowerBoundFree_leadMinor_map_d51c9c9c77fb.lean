-- Prove2me | Theorems.hex_a1.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_map_d51c9c9c77fb
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_map_d51c9c9c77fb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:48:39.113243+00:00
-- url     : https://prove2.me/theorems/a1ef65f5-6e13-4620-9317-2b9a4efd7c30
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free lead Minor map d51c9c9c77fb: P2 M Ground Theory Heights  Heights Lower Bound Free lead Minor map d51c9c9c77fb
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free lead Minor map d51c9c9c77fb construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free lead Minor map d51c9c9c77fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PGenLeadMinorNeZero.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PGenLeadMinorNeZero.lean#L11-L16

import Mathlib
import Definitions.hex_3b.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGenLeadMinorNeZero
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_map_d51c9c9c77fb {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (a : Fin (n - 1)) :
    f (leadMinor M a) = leadMinor (f.mapMatrix M) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«leadMinor_map» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_map_d51c9c9c77fb
