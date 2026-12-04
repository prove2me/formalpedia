-- Prove2me | Theorems.hex_60.hex_c4.Thm_stoppedExcursionTerminalIntensityFromMarkLawV9
-- name    : stoppedExcursionTerminalIntensityFromMarkLawV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:59:20.365536+00:00
-- url     : https://prove2.me/theorems/60c46e35-362c-5989-bf50-6b883c0b4f14
-- title:
--   Terminal excursion marks supply the finite killing intensity
-- statement:
--   The killing intensity is the terminal mark law multiplied by the killing rate. It gives no mass to finite marks, and its total mass is exactly the killing rate, including zero killing.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06 Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionTerminalIntensityFromMarkLawV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (hTerm : Measurable term) (q : ℝ) (hq : 0 ≤ q) (hSurv : SurvivalLaw P life q)
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (hSome : MeasurableEmbedding (Option.some : ExcursionMarkV2 → Option ExcursionMarkV2))
    (hInf : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤}) :
    ∃ ν : Measure ExcursionMarkV2, ν Set.univ = ENNReal.ofReal q ∧
      ν {z | excursionLifetimeV2 z ≠ ⊤} = 0 ∧
      ∀ B : Set ExcursionMarkV2, MeasurableSet B →
        ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B} := by sorry
