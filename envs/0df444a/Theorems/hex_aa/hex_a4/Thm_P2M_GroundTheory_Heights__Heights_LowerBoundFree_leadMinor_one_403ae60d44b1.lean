-- Prove2me | Theorems.hex_aa.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_one_403ae60d44b1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_one_403ae60d44b1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:41:34.934219+00:00
-- url     : https://prove2.me/theorems/aaa49e6c-1253-4a14-b1e6-07abd1fbba8d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free lead Minor one 403ae60d44b1: P2 M Ground Theory Heights  Heights Lower Bound Free lead Minor one 403ae60d44b1
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free lead Minor one 403ae60d44b1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free lead Minor one 403ae60d44b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PGenLeadMinorNeZero.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PGenLeadMinorNeZero.lean#L18-L34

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_one_403ae60d44b1 {R : Type} [CommRing R] {n : ℕ} (a : Fin (n - 1)) :
    leadMinor (1 : Matrix (Fin n) (Fin n) R) a = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«leadMinor_one» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_one_403ae60d44b1
