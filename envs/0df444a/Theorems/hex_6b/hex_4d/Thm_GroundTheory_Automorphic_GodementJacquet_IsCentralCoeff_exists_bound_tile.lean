-- Prove2me | Theorems.hex_6b.hex_4d.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_exists_bound_tile
-- name    : GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.exists_bound_tile
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:56.532254+00:00
-- url     : https://prove2.me/theorems/6b4da041-76a7-52a2-8cc7-a2398092dc5a
-- title:
--   Is Central Coeff: exists bound tile
-- statement:
--   The Is Central Coeff construction uses the exists bound tile property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L199-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L199-L206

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
open GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff
variable {α : ℂ} {c : GL (Fin m) F → ℂ}

theorem GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.exists_bound_tile [NeZero m] (hc : IsCentralCoeff m α c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ tile F m 0, ‖c g‖ ≤ B := by sorry
