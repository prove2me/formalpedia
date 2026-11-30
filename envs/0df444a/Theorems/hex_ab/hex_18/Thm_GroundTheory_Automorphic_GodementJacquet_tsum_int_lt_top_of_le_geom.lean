-- Prove2me | Theorems.hex_ab.hex_18.Thm_GroundTheory_Automorphic_GodementJacquet_tsum_int_lt_top_of_le_geom
-- name    : GroundTheory.Automorphic.GodementJacquet.tsum_int_lt_top_of_le_geom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:50.270168+00:00
-- url     : https://prove2.me/theorems/ab183eca-a6b1-5f60-8303-7b4d40099a9c
-- title:
--   Godement Jacquet: tsum int lt top of le geom
-- statement:
--   The Godement Jacquet construction uses the tsum int lt top of le geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L92-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L92-L105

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

theorem GroundTheory.Automorphic.GodementJacquet.tsum_int_lt_top_of_le_geom {a : ℤ → ℝ≥0∞} {j₀ : ℤ} {M r : ℝ≥0∞} (hM : M ≠ ∞) (hr : r < 1)
    (h0 : ∀ j < j₀, a j = 0) (h1 : ∀ k : ℕ, a (j₀ + k) ≤ M * r ^ k) : ∑' j, a j < ∞ := by sorry
