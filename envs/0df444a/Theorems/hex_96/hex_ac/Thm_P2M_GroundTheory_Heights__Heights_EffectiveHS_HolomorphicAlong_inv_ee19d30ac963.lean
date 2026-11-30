-- Prove2me | Theorems.hex_96.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_inv_ee19d30ac963
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_inv_ee19d30ac963
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:53:37.800259+00:00
-- url     : https://prove2.me/theorems/96ac44bd-62c1-5f77-af47-3bcbf160c050
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along inv ee19d30ac963: P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along inv ee19d30ac963
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along inv ee19d30ac963 construction uses the P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along inv ee19d30ac963 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L14-L18

import Mathlib
import Definitions.hex_a4.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShareBound
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Definitions.hex_d4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShare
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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_inv_ee19d30ac963 {z : MS → (Fin n → ℂ)} {u : MS → ℂ}
    (hu : HolomorphicAlong z u) (h0 : ∀ p, u p ≠ 0) : HolomorphicAlong z (fun p => (u p)⁻¹) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«HolomorphicAlong».«inv» := P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_inv_ee19d30ac963
