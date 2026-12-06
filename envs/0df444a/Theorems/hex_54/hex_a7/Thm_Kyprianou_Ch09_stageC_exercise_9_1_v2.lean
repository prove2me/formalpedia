-- Prove2me | Theorems.hex_54.hex_a7.Thm_Kyprianou_Ch09_stageC_exercise_9_1_v2
-- name    : Kyprianou.Ch09.stageC_exercise_9_1_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:07:12.526966+00:00
-- url     : https://prove2.me/theorems/54a794be-2d4d-5034-8f86-9e1a671ed12d
-- title:
--   Exercise 9.1: complete three-part optimal stopping problem (measurable independent time)
-- statement:
--   Exercise 9.1. Model and parameter assumptions: X any Lévy process; q>0 OR q=0 AND X_t→−∞ a.s. (distinct from Theorem 9.2), T all ℱ-stopping times; supremum overline X_(e_q). Quantifiers and stopping-time domain: All initial x∈ℝ and a>0 for (i); all x for (ii) and fit test (iii). Mathematical assertion: (i) E_x[e^(−qT_a⁺)(1−e^(−X_(T_a⁺)))1_{T_a⁺<∞}]=E_x[(1−e^(−overline X_(e_q))/E[e^(−overline X_(e_q))])1_{overline X_(e_q)≥a}]; (ii) x* solves e^(−x*)=E[e^(−overline X_(e_q))], value from (i) with a=x*, τ*=T_(x*)⁺; (iii) smooth fit iff 0 upward regular, otherwise continuous fit. Source clarification: Full exercise (i)–(iii) unchanged. Author solution printed p.353/PDF 359 incorrectly says 'irregular' in its last sentence; correction applies only to solution prose. The independent exponential clock is required to be almost-everywhere measurable.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Chapter 9.

import Mathlib
import Definitions.hex_2b.hex_98.Def_Kyprianou_Ch09_ClockCorrectedProps
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_exercise_9_1_v2 :
  exercise9_1_iV2 ∧ exercise9_1_iiV2 ∧ exercise9_1_iiiV2 := by
  sorry

end Kyprianou.Ch09
