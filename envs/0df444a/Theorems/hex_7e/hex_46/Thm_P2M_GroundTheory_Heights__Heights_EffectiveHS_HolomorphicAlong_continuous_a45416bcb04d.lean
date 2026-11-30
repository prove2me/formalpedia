-- Prove2me | Theorems.hex_7e.hex_46.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_continuous_a45416bcb04d
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_continuous_a45416bcb04d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:41:01.342562+00:00
-- url     : https://prove2.me/theorems/7e46a2f8-4b62-5d86-8cb2-6ac29abc8e0e
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along continuous a45416bcb04d: P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along continuous a45416bcb04d
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along continuous a45416bcb04d construction uses the P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along continuous a45416bcb04d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L32-L40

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_continuous_a45416bcb04d {z : MS → (Fin n → ℂ)} {u : MS → ℂ}
    (hu : HolomorphicAlong z u) : Continuous u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«HolomorphicAlong».«continuous» := P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_continuous_a45416bcb04d
