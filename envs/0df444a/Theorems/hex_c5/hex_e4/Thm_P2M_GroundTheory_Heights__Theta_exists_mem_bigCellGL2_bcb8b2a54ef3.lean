-- Prove2me | Theorems.hex_c5.hex_e4.Thm_P2M_GroundTheory_Heights__Theta_exists_mem_bigCellGL2_bcb8b2a54ef3
-- name    : P2M_GroundTheory_Heights__Theta_exists_mem_bigCellGL2_bcb8b2a54ef3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:41.640894+00:00
-- url     : https://prove2.me/theorems/c5e4716a-2cc8-46f6-9a7d-557ccb659671
-- title:
--   P2 M Ground Theory Heights  Theta exists mem big Cell GL2 bcb8b2a54ef3: P2 M Ground Theory Heights  Theta exists mem big Cell GL2 bcb8b2a54ef3
-- statement:
--   The P2 M Ground Theory Heights  Theta exists mem big Cell GL2 bcb8b2a54ef3 construction uses the P2 M Ground Theory Heights  Theta exists mem big Cell GL2 bcb8b2a54ef3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L45-L48

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise

theorem P2M_GroundTheory_Heights__Theta_exists_mem_bigCellGL2_bcb8b2a54ef3 (K : Type*) [Field K] :
    ∃ g : GL (Fin 2) K, g ∈ bigCellGL2 K := by sorry

alias «GroundTheory».«Heights₂».«Theta».«exists_mem_bigCellGL2» := P2M_GroundTheory_Heights__Theta_exists_mem_bigCellGL2_bcb8b2a54ef3
