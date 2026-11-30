-- Prove2me | Theorems.hex_5d.hex_30.Thm_GlobalTheory_FlatAnalytic_entry_analyticAt
-- name    : GlobalTheory.FlatAnalytic.entry_analyticAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:35.340699+00:00
-- url     : https://prove2.me/theorems/5d307238-e3fa-4e5a-9094-375f1bfab7d7
-- title:
--   Flat Analytic: entry analytic At
-- statement:
--   The Flat Analytic construction uses the entry analytic At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodFlatMapRealAnalytic.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodFlatMapRealAnalytic.lean#L34-L37

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalytic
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
noncomputable section
open GlobalTheory GlobalTheory.FlatAnalytic

theorem GlobalTheory.FlatAnalytic.entry_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ)
    {b : E} (hb : b ∈ B) (i j : Fin g) : AnalyticAt ℝ (fun b => τ b i j) b := by sorry
