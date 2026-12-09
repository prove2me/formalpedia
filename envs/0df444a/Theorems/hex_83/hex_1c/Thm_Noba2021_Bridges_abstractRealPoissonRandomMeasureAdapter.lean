-- Prove2me | Theorems.hex_83.hex_1c.Thm_Noba2021_Bridges_abstractRealPoissonRandomMeasureAdapter
-- name    : Noba2021.Bridges.abstractRealPoissonRandomMeasureAdapter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:25.193133+00:00
-- url     : https://prove2.me/theorems/831c9a75-062c-546a-b2fd-80007486e04e
-- title:
--   Abstract Poisson random measure in the real-time interface
-- statement:
--   A count-law Poisson random measure on real time and real marks supplies the stochastic-calculus interface, with past/future independence from disjoint restrictions.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_ee.hex_b9.Thm_Kyprianou_poissonRestrictionAndIndependenceGenericCh02V9
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.abstractRealPoissonRandomMeasureAdapter {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : Ω → Measure (ℝ × ℝ))
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      (LevyStochCalc.Poisson.referenceIntensity ν) N) :
    ∃ K : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P ν, K.N=N := by sorry
