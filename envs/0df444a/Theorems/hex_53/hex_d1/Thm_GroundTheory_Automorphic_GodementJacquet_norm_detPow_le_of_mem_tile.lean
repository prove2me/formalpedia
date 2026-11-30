-- Prove2me | Theorems.hex_53.hex_d1.Thm_GroundTheory_Automorphic_GodementJacquet_norm_detPow_le_of_mem_tile
-- name    : GroundTheory.Automorphic.GodementJacquet.norm_detPow_le_of_mem_tile
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:49.728178+00:00
-- url     : https://prove2.me/theorems/53d1d60d-a560-5fd1-8685-99fe82b4b4f2
-- title:
--   Godement Jacquet: norm det Pow le of mem tile
-- statement:
--   The Godement Jacquet construction uses the norm det Pow le of mem tile property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L258-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L258-L270

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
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
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)] [NeZero m] {α : ℂ}
  {c : GL (Fin m) F → ℂ}

theorem GroundTheory.Automorphic.GodementJacquet.norm_detPow_le_of_mem_tile {g : GL (Fin m) F} (hg : g ∈ tile F m 0) (s : ℂ) :
    ‖detPow g s‖ ≤ 1 + ‖qs F s‖ ^ m := by sorry
