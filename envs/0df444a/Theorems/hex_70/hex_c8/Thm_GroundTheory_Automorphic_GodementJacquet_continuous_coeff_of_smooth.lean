-- Prove2me | Theorems.hex_70.hex_c8.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_coeff_of_smooth
-- name    : GroundTheory.Automorphic.GodementJacquet.continuous_coeff_of_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:25:41.983912+00:00
-- url     : https://prove2.me/theorems/70c82364-dd89-475b-98c3-c6e1e811a658
-- title:
--   Godement Jacquet: continuous coeff of smooth
-- statement:
--   The Godement Jacquet construction uses the continuous coeff of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L223-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L223-L230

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
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.Automorphic.GodementJacquet.continuous_coeff_of_smooth (ρ : Representation ℂ G W) {v : W}
    (hv : v ∈ smoothVectors ρ) (ℓ : Module.Dual ℂ W) : Continuous fun g => ℓ (ρ g v) := by sorry
