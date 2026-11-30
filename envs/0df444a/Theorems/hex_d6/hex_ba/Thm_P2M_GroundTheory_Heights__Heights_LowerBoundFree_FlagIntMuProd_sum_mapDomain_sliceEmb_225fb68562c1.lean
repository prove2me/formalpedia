-- Prove2me | Theorems.hex_d6.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sum_mapDomain_sliceEmb_225fb68562c1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sum_mapDomain_sliceEmb_225fb68562c1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:50:12.788125+00:00
-- url     : https://prove2.me/theorems/d6ba384a-e5fa-438f-96db-151ff2359fa1
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod sum map Domain slice Emb 225fb68562c1: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod sum map Domain slice
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod sum map Domain slice Emb 225fb68562c1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod sum map Domain slice Emb 225fb68562c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean#L33-L44

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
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
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sum_mapDomain_sliceEmb_225fb68562c1 (A : Ψ → (Fin N →₀ ℕ)) :
    ∑ τ, Finsupp.mapDomain (sliceEmb τ) (A τ) = glue A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«sum_mapDomain_sliceEmb» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_sum_mapDomain_sliceEmb_225fb68562c1
