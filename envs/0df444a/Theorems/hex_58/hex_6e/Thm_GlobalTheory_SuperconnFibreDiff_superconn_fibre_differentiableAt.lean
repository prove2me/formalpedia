-- Prove2me | Theorems.hex_58.hex_6e.Thm_GlobalTheory_SuperconnFibreDiff_superconn_fibre_differentiableAt
-- name    : GlobalTheory.SuperconnFibreDiff.superconn_fibre_differentiableAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:26:16.304243+00:00
-- url     : https://prove2.me/theorems/586e62d3-5fc4-5450-b628-922ffb15bae0
-- title:
--   Superconn Fibre Diff: superconn fibre differentiable At
-- statement:
--   The Superconn Fibre Diff construction uses the superconn fibre differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtSuperconnFibre.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtSuperconnFibre.lean#L13-L21

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_81.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtSuperconnFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.SuperconnFibreDiff

theorem GlobalTheory.SuperconnFibreDiff.superconn_fibre_differentiableAt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ}, IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ∀ (β : Fin n → E) (u : ℝ) (f : (Fin g → ℂ) → Ext (n + n + g)), ContDiff ℝ ∞ f → ∀ (b : E), b ∈ B → ∀ (z : Fin g → ℂ), DifferentiableAt ℝ (superconn τ h β u fun P => f P.2) (b, z) := by sorry
