-- Prove2me | Theorems.hex_6a.hex_39.Thm_rogozinConstantPositivityPrecludesCompoundPoissonV1
-- name    : rogozinConstantPositivityPrecludesCompoundPoissonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:11:32.11753+00:00
-- url     : https://prove2.me/theorems/6a3940c1-6eed-55f4-b519-e4254b936429
-- title:
--   Constant nontrivial positivity excludes compound Poisson
-- statement:
--   A process whose weak positive marginal probability at every positive time equals a fixed rho strictly between zero and one cannot be a zero-drift compound Poisson process.
-- source:
--   Kyprianou Chapter 7, Exercises 7.4 and 7.7

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

theorem rogozinConstantPositivityPrecludesCompoundPoissonV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (rho : ℝ) (hRho : 0 < rho ∧ rho < 1)
    (hPos : ∀ t : NNReal, 0 < t →
      P {w | 0 ≤ X t w} = ENNReal.ofReal rho) :
    ¬ IsCompoundPoissonProcess P X := by sorry
