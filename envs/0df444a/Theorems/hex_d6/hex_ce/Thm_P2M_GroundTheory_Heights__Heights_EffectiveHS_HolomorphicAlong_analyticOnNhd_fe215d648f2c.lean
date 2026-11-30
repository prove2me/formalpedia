-- Prove2me | Theorems.hex_d6.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_analyticOnNhd_fe215d648f2c
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_analyticOnNhd_fe215d648f2c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:58.144861+00:00
-- url     : https://prove2.me/theorems/d6ced6e6-bd13-42b3-aeb5-0a670f7cb8cc
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along analytic On Nhd fe215d648f2c: P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along analytic On Nhd fe215d648f2c
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along analytic On Nhd fe215d648f2c construction uses the P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along analytic On Nhd fe215d648f2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L13-L30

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_analyticOnNhd_fe215d648f2c {z : MS → (Fin n → ℂ)} {u : MS → ℂ}
    (hu : HolomorphicAlong z u) (e : OpenPartialHomeomorph MS (Fin n → ℂ))
    (hz : ∀ q ∈ e.source, z q = e q) : AnalyticOnNhd ℂ (u ∘ e.symm) e.target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«HolomorphicAlong».«analyticOnNhd» := P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_analyticOnNhd_fe215d648f2c
