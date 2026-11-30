-- Prove2me | Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_centralUnif_zpow_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.ordDet_centralUnif_zpow_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:02.106195+00:00
-- url     : https://prove2.me/theorems/829d2ed4-2151-588d-a7c9-111a3544a5fe
-- title:
--   Godement Jacquet: ord Det central Unif zpow mul
-- statement:
--   The Godement Jacquet construction uses the ord Det central Unif zpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L43-L45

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

theorem GroundTheory.Automorphic.GodementJacquet.ordDet_centralUnif_zpow_mul (j : ℤ) (g : GL (Fin m) F) :
    ordDet (centralUnif F m ^ j * g) = j * m + ordDet g := by sorry
