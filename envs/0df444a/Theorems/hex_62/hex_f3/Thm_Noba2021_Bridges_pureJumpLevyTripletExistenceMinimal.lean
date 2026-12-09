-- Prove2me | Theorems.hex_62.hex_f3.Thm_Noba2021_Bridges_pureJumpLevyTripletExistenceMinimal
-- name    : Noba2021.Bridges.pureJumpLevyTripletExistenceMinimal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:11:59.650172+00:00
-- url     : https://prove2.me/theorems/62f3c886-9aaf-5ac5-8dd7-79006c957cbd
-- title:
--   Pure-jump existence with a minimal exponent interface
-- statement:
--   Use the library pure-jump process with its intrinsic Lévy–Khintchine exponent.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

theorem Noba2021.Bridges.pureJumpLevyTripletExistenceMinimal (T : ProbabilityTheory.LevyKhintchineTriple)
    (hzero : T.gaussianVariance=0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (μ : MeasureTheory.Measure Ω) (X : NNReal → Ω → ℝ),
        MeasureTheory.IsProbabilityMeasure μ ∧ ProbabilityTheory.IsLevyProcess X μ ∧
        (∀ t, Measurable (X t)) ∧ ∀ (t : NNReal) (ξ : ℝ),
          MeasureTheory.charFun (μ.map (X t)) ξ = Complex.exp ((((t:ℝ):ℂ))*
            (Complex.I*((T.drift*ξ:ℝ):ℂ) +
              MeasureTheory.integral T.levyMeasure (ProbabilityTheory.levyCompensatedIntegrand ξ))) := by sorry
