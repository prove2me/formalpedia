-- Prove2me | Theorems.hex_4f.hex_1e.Thm_GlobalTheory_ThetaMetSmooth_analyticOnNhd_of_differentiableOn
-- name    : GlobalTheory.ThetaMetSmooth.analyticOnNhd_of_differentiableOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:35.381672+00:00
-- url     : https://prove2.me/theorems/4f1ec025-c771-5264-9cfe-4bda1907e408
-- title:
--   Theta Met Smooth: analytic On Nhd of differentiable On
-- statement:
--   The Theta Met Smooth construction uses the analytic On Nhd of differentiable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodQuadraticFormsSmooth.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodQuadraticFormsSmooth.lean#L30-L43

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

theorem GlobalTheory.ThetaMetSmooth.analyticOnNhd_of_differentiableOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by sorry
