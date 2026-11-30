-- Prove2me | Theorems.hex_49.hex_23.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_term_f40617f853b4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_term_f40617f853b4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:45.644401+00:00
-- url     : https://prove2.me/theorems/49235500-9aec-49e1-8e51-a95d861b9a11
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch term f40617f853b4: P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch term f40617f853b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch term f40617f853b4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vandermonde Branch term f40617f853b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandermondeBranch.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandermondeBranch.lean#L20-L32

import Mathlib
import Definitions.hex_94.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
import Definitions.hex_01.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandermondeBranch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open Polynomial Finset Equiv

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_term_f40617f853b4 {j : ℕ} (v : Fin j → ℚ) (σ : Perm (Fin j)) (i₀ : Fin j) :
    v (σ i₀) * ∏ i : Fin j, (descPochhammer ℚ (i : ℕ)).eval
        (Function.update v (σ i₀) (v (σ i₀) - 1) (σ i)) =
      (∏ i : Fin j, (descPochhammer ℚ (i : ℕ)).eval (v (σ i))) * (v (σ i₀) - (i₀ : ℕ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VandermondeBranch».«term» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_term_f40617f853b4
