-- Prove2me | Theorems.hex_a5.hex_5b.Thm_GroundTheory_Automorphic_GodementJacquet_coe_centralUnif
-- name    : GroundTheory.Automorphic.GodementJacquet.coe_centralUnif
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:07:44.019946+00:00
-- url     : https://prove2.me/theorems/a55b9fe6-a7ad-54c9-b119-b36e7bd3f6a7
-- title:
--   Godement Jacquet: coe central Unif
-- statement:
--   The Godement Jacquet construction uses the coe central Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L20-L24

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

theorem GroundTheory.Automorphic.GodementJacquet.coe_centralUnif :
    ((centralUnif F m : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) =
      (uniformizer F : F) • (1 : Matrix (Fin m) (Fin m) F) := by sorry
