-- Prove2me | Theorems.hex_c0.hex_0b.Thm_GroundTheory_Automorphic_GodementJacquet_centralUnif_zpow_mul_mem_tile_iff
-- name    : GroundTheory.Automorphic.GodementJacquet.centralUnif_zpow_mul_mem_tile_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:01.125237+00:00
-- url     : https://prove2.me/theorems/c00b1f9c-ea50-597c-8f0b-6e1723f2f4e1
-- title:
--   Godement Jacquet: central Unif zpow mul mem tile iff
-- statement:
--   The Godement Jacquet construction uses the central Unif zpow mul mem tile iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L99-L104

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.centralUnif_zpow_mul_mem_tile_iff (j : ℤ) (g : GL (Fin m) F) :
    centralUnif F m ^ j * g ∈ tile F m j ↔ g ∈ tile F m 0 := by sorry
