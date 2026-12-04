-- Prove2me | Theorems.hex_a1.hex_e0.Thm_stoppedExcursionLifetimeTerminalAndPriorRectangleV9
-- name    : stoppedExcursionLifetimeTerminalAndPriorRectangleV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:44:17.296158+00:00
-- url     : https://prove2.me/theorems/a1e0e393-3189-52a9-88c3-3431d47e3ba6
-- title:
--   Joint survival, prior configuration and terminal-mark law
-- statement:
--   The joint event that killing has not occurred by a later time, the earlier prefix passes a test, and the terminal mark passes a test has probability equal to the normalized prefix probability times later survival times the terminal-mark probability.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Theorems.hex_e2.hex_ef.Thm_stoppedExcursionTerminalTestOnSurvivalV8
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionLifetimeTerminalAndPriorRectangleV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (s t : NNReal) (hst : s ≤ t)
    (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A)
    (C : Set (Option ExcursionMarkV2)) (hC : MeasurableSet C) :
    let pre (w : Ω) := (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let alive (u : NNReal) : Set Ω := {w | (u : WithTop NNReal) < life w}
    let Q (u : NNReal) := (P (alive u))⁻¹ • P.restrict (alive u)
    P {w | (t : WithTop NNReal) < life w ∧ pre w ∈ A ∧ term w ∈ C} =
      Q s {w | pre w ∈ A} * ENNReal.ofReal (Real.exp (-q * (t:ℝ))) * P {w | term w ∈ C} := by sorry
