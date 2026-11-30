-- Prove2me | Theorems.hex_81.hex_11.Thm_levy_foundations_arrivalGammaLaw
-- name    : levy_foundations_arrivalGammaLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T21:50:05.958834+00:00
-- url     : https://prove2.me/theorems/8111ff85-4e49-46f8-ab39-ca88461d3de1
-- title:
--   Arrival of independent exponential interarrivals has Gamma law
-- statement:
--   Arrival of independent exponential interarrivals has Gamma law.
-- source:
--   https://github.com/slink/LeanLevy/blob/7e73fd9b23ad52956ec2756a815889a783131ce4/LeanLevy/Processes/CompoundPoissonLaw.lean#L208

import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Definitions.hex_6e.hex_44.Def_levy_foundations_arrival
import Definitions.hex_74.hex_7d.Def_levy_foundations_jumpCount
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_94.hex_e1.Def_levy_foundations_arrivalGammaDensityReal
import Definitions.hex_cd.hex_8f.Def_levy_foundations_arrivalGammaDensity
import Definitions.hex_64.hex_64.Def_levy_foundations_arrivalSurvivalPolynomial
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal

theorem levy_foundations_arrivalGammaLaw
    {Ω : Type*} [MeasurableSpace Ω] {τ Y : ℕ → Ω → ℝ}
    {r : ℝ≥0} {ν' : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : LevyFoundations.IsCompoundPoissonDriver τ Y r ν' μ) (hr : 0 < r) (n : ℕ) :
    μ.map (LevyFoundations.arrival τ n) =
      volume.withDensity (LevyFoundations.arrivalGammaDensity (r : ℝ) n) := by sorry
