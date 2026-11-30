-- Prove2me | Theorems.hex_be.hex_99.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_pow_4669350e8482
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_pow_4669350e8482
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:41:26.183453+00:00
-- url     : https://prove2.me/theorems/be995f99-f340-567f-b37a-f0eaa7171430
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along pow 4669350e8482: P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along pow 4669350e8482
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along pow 4669350e8482 construction uses the P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along pow 4669350e8482 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L49-L53

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_pow_4669350e8482 {z : MS → (Fin n → ℂ)} {u : MS → ℂ}
    (hu : HolomorphicAlong z u) (k : ℕ) : HolomorphicAlong z (fun p => u p ^ k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«HolomorphicAlong».«pow» := P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_pow_4669350e8482
