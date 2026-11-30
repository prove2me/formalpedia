-- Prove2me | Theorems.hex_70.hex_e8.Thm_GroundTheory_Automorphic_GodementJacquet_apply_zpow_of_apply_eq_smul
-- name    : GroundTheory.Automorphic.GodementJacquet.apply_zpow_of_apply_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:23:51.397025+00:00
-- url     : https://prove2.me/theorems/70e8a7fd-99a9-4b97-ae5c-106ca478f169
-- title:
--   Godement Jacquet: apply zpow of apply eq smul
-- statement:
--   The Godement Jacquet construction uses the apply zpow of apply eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L205-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L205-L219

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem GroundTheory.Automorphic.GodementJacquet.apply_zpow_of_apply_eq_smul (ρ : Representation ℂ G W) {g : G} {α : ℂ} (hα0 : α ≠ 0)
    (hα : ∀ v, ρ g v = α • v) (k : ℤ) (v : W) : ρ (g ^ k) v = α ^ k • v := by sorry
