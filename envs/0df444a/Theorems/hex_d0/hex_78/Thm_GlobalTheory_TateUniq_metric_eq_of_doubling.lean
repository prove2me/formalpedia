-- Prove2me | Theorems.hex_d0.hex_78.Thm_GlobalTheory_TateUniq_metric_eq_of_doubling
-- name    : GlobalTheory.TateUniq.metric_eq_of_doubling
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:24.491705+00:00
-- url     : https://prove2.me/theorems/d0785310-d7ee-47cc-ab90-3a9f874656a7
-- title:
--   Tate Uniq: metric eq of doubling
-- statement:
--   The Tate Uniq construction uses the metric eq of doubling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricRatioPeriodicConstant.lean#L8-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricRatioPeriodicConstant.lean#L8-L89

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_ee.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricRatioPeriodicConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TateUniq

theorem GlobalTheory.TateUniq.metric_eq_of_doubling : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (m h : Pt E g → ℝ) (φ : Pt E g → ℂ), (∀ P ∈ cov B g, 0 < m P) → (∀ P ∈ cov B g, 0 < h P) → (∀ l ∈ stdLat g, ∀ P ∈ cov B g, m (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ l P) * ‖j l P‖ ^ 2 = m P) → (∀ l ∈ stdLat g, ∀ P ∈ cov B g, h (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ l P) * ‖j l P‖ ^ 2 = h P) → (∀ b ∈ B, Continuous fun z => m (b, z)) → (∀ b ∈ B, Continuous fun z => h (b, z)) → (∀ P ∈ cov B g, m (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulN 2 P) = m P ^ 4 * ‖φ P‖ ^ 2) → (∀ P ∈ cov B g, h (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.mulN 2 P) = h P ^ 4 * ‖φ P‖ ^ 2) → Set.EqOn m h (cov B g) := by sorry
