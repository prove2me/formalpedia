-- Prove2me | Theorems.hex_99.hex_97.Thm_GlobalTheory_ThetaMetSmooth_smooth_main
-- name    : GlobalTheory.ThetaMetSmooth.smooth_main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:10:36.215021+00:00
-- url     : https://prove2.me/theorems/999718db-991b-50cd-89bc-8853d1eeacb2
-- title:
--   Theta Met Smooth: smooth main
-- statement:
--   The Theta Met Smooth construction uses the smooth main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodQuadraticFormsSmooth.lean#L77-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodQuadraticFormsSmooth.lean#L77-L98

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetSmooth
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem GlobalTheory.ThetaMetSmooth.smooth_main {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) :
    ContDiffOn ℝ ∞ (flat τ) (cov B g) ∧ ContDiffOn ℝ ∞ (quad τ) (cov B g) ∧
      ContDiffOn ℝ ∞ (reQuad τ) (cov B g) := by sorry
