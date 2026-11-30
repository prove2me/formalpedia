-- Prove2me | Theorems.hex_7e.hex_b8.Thm_GlobalTheory_MetricUniq_metric_eq_of_ddc_eq
-- name    : GlobalTheory.MetricUniq.metric_eq_of_ddc_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:51.333732+00:00
-- url     : https://prove2.me/theorems/7eb828d7-ef69-47a4-b905-24639c62749e
-- title:
--   Metric Uniq: metric eq of ddc eq
-- statement:
--   The Metric Uniq construction uses the metric eq of ddc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricDeterminedByCurvatureZeroSection.lean#L13-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricDeterminedByCurvatureZeroSection.lean#L13-L60

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCoversStatement
import Definitions.hex_58.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicHolomorphicDerivativeStatement
import Definitions.hex_ba.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstantStatement
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcEqualDifferencePluriharmonicStatement
import Definitions.hex_89.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSection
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
open GlobalTheory GlobalTheory.MetricUniq

theorem GlobalTheory.MetricUniq.metric_eq_of_ddc_eq : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (h₁ h₂ : Pt E g → ℝ), IsMetric B τ (stdLat g) j h₁ → IsMetric B τ (stdLat g) j h₂ → (∀ P ∈ cov B g, ∀ v w : Pt E g, ddc (fun Q => Real.log (h₁ Q)) P v w = ddc (fun Q => Real.log (h₂ Q)) P v w) → (∀ b ∈ B, h₁ (zeroSec g b) = h₂ (zeroSec g b)) → Set.EqOn h₁ h₂ (cov B g) := by sorry
