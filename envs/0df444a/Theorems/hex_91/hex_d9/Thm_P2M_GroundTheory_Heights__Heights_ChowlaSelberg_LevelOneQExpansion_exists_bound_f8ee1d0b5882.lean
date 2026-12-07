-- Prove2me | Theorems.hex_91.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_bound_f8ee1d0b5882
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_bound_f8ee1d0b5882
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:39.504663+00:00
-- url     : https://prove2.me/theorems/91d9e494-dc91-50b2-8e65-ed475d652c47
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists bound f8ee1d0b5882: P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists bound f8ee1d0b5882
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists bound f8ee1d0b5882 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists bound f8ee1d0b5882 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L33-L48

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

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_bound_f8ee1d0b5882 {a : PowerSeries ℤ} {B : ℝ} {F : ℍ → ℂ}
    (h : ∀ τ : ℍ, B < τ.im → HasSum (term a (𝕢 1 τ)) (F τ)) :
    ∃ B' r M : ℝ, B ≤ B' ∧ 0 < r ∧ (∀ τ : ℍ, B' < τ.im → ‖𝕢 1 (τ : ℂ)‖ < r) ∧
      ∀ (z : ℂ) (n : ℕ), ‖term a z n‖ ≤ M * (‖z‖ / r) ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«LevelOneQExpansion».«exists_bound» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_bound_f8ee1d0b5882
