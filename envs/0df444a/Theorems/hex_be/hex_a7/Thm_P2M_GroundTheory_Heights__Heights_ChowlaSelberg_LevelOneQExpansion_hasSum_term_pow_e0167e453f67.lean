-- Prove2me | Theorems.hex_be.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_hasSum_term_pow_e0167e453f67
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_hasSum_term_pow_e0167e453f67
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:47.43146+00:00
-- url     : https://prove2.me/theorems/bea73583-0105-5ea3-90d6-be3638b78510
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion has Sum term pow e0167e453f67: P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion has Sum term pow e0167e45
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion has Sum term pow e0167e453f67 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion has Sum term pow e0167e453f67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L77-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L77-L91

import Mathlib
import Definitions.hex_fd.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LevelOneQExpansion
import Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
open scoped Real MatrixGroups Manifold
local notation "𝕢" => Function.Periodic.qParam
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.LevelOneQExpansion

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_hasSum_term_pow_e0167e453f67 {a : PowerSeries ℤ} {z u : ℂ}
    (ha : Summable fun n ↦ ‖term a z n‖) (hu : HasSum (term a z) u) (N : ℕ) :
    HasSum (term (a ^ N) z) (u ^ N) ∧ Summable fun n ↦ ‖term (a ^ N) z n‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«LevelOneQExpansion».«hasSum_term_pow» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_hasSum_term_pow_e0167e453f67
