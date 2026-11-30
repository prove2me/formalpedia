-- Prove2me | Theorems.hex_59.hex_5d.Thm_GlobalTheory_Survey_MatrixExponentialEntries_wt_eq
-- name    : GlobalTheory.Survey.MatrixExponentialEntries.wt_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:41.629362+00:00
-- url     : https://prove2.me/theorems/595d1bcb-731f-4ac1-ba20-73e09d70d5b8
-- title:
--   Matrix Exponential Entries: wt eq
-- statement:
--   The Matrix Exponential Entries construction uses the wt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean#L20-L46

import Mathlib
import Definitions.hex_9b.hex_12.Def_Formalism_PeriodIntegrals_CapelliEig
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.MatrixExponentialEntries
open PI.UpqRep

theorem GlobalTheory.Survey.MatrixExponentialEntries.wt_eq {ε : Fin 1 → Bool} (m : ℤ) (μ : Fin 1 → ℝ) (v : ℂ) (hv : v ≠ 0)
    (h : IsWtOn (Kset ε) (chi m) μ v) : μ = fun _ => (m : ℝ) := by sorry
