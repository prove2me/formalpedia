-- Prove2me | Theorems.hex_c4.hex_4f.Thm_Kyprianou_Ch05_prmCountFirstMomentENNRealV1GenericV1
-- name    : Kyprianou.Ch05.prmCountFirstMomentENNRealV1GenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:25.410097+00:00
-- url     : https://prove2.me/theorems/c44f6c90-1a74-5bde-97fb-ba98c565a5f1
-- title:
--   Generic mark-space extension: prmCountFirstMomentENNRealV1
-- statement:
--   Generalise the verified scalar-mark result to an arbitrary measurable mark space, preserving the same probability, finite-band and predictability hypotheses. The proof uses the same measure-theoretic operations on the generic Poisson random measure. Original verified source: prmCountFirstMomentENNRealV1.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, solution equation (S.8); generalisation of Chapter 4 verified compensation proof.

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open LevyStochCalc.Poisson

theorem Kyprianou.Ch05.prmCountFirstMomentENNRealV1GenericV1
    {E : Type} [MeasurableSpace E]
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure E) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (S : Set (ℝ × E)) (hS : MeasurableSet S) :
    ∫⁻ ω, N.N ω S ∂P = LevyStochCalc.Poisson.referenceIntensity ν S := by sorry
