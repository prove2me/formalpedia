-- Prove2me | Theorems.hex_5e.hex_a9.Thm_GlobalTheory_T_metric_bundle_isomorphism_flat
-- name    : GlobalTheory.T.metric_bundle_isomorphism_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:32:55.382441+00:00
-- url     : https://prove2.me/theorems/5ea98096-f33b-4f61-b5aa-8e6f48f6f452
-- title:
--   T: metric bundle isomorphism flat
-- statement:
--   The T construction uses the metric bundle isomorphism flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricBundleIsomorphismFlatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricBundleIsomorphismFlatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlat
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.metric_bundle_isomorphism_flat : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (M : Submodule ℤ (Fl g)) (j j' : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ) (φ : Pt E g → ℂ), IsMetric B τ M j h → ChernIsFlat B τ h → IsBundleIso B τ M j j' φ → IsMetric B τ M j' (fun P => h P / ‖φ P‖ ^ 2) ∧ ChernIsFlat B τ (fun P => h P / ‖φ P‖ ^ 2) := by sorry
