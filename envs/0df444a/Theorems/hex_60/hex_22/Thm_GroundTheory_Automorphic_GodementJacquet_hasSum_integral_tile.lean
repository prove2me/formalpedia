-- Prove2me | Theorems.hex_60.hex_22.Thm_GroundTheory_Automorphic_GodementJacquet_hasSum_integral_tile
-- name    : GroundTheory.Automorphic.GodementJacquet.hasSum_integral_tile
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:09:35.182069+00:00
-- url     : https://prove2.me/theorems/60227117-7332-52ab-88fe-f70cddad20e7
-- title:
--   Godement Jacquet: has Sum integral tile
-- statement:
--   The Godement Jacquet construction uses the has Sum integral tile property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L122-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/IsAddHaarMeasureMatrixMeasureFinSq.lean#L122-L141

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
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]

theorem GroundTheory.Automorphic.GodementJacquet.hasSum_integral_tile [NeZero m] (μ : Measure (GL (Fin m) F)) [μ.IsMulLeftInvariant]
    {f : GL (Fin m) F → ℂ} (hf : Integrable f μ) :
    HasSum (fun j : ℤ => ∫ g in tile F m 0, f (centralUnif F m ^ j * g) ∂μ) (∫ g, f g ∂μ) := by sorry
