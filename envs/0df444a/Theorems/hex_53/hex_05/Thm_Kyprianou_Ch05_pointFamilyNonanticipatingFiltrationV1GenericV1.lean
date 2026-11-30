-- Prove2me | Theorems.hex_53.hex_05.Thm_Kyprianou_Ch05_pointFamilyNonanticipatingFiltrationV1GenericV1
-- name    : Kyprianou.Ch05.pointFamilyNonanticipatingFiltrationV1GenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:31:22.917806+00:00
-- url     : https://prove2.me/theorems/5305f8a1-f496-4b2c-8948-92c067033782
-- title:
--   Generic Canonical non-negative-time Poisson measure has a nonanticipating filtration
-- statement:
--   Extend the verified scalar point-family construction to general measurable mark spaces, including paired jump marks.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, equation (S.8).

import Mathlib
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.pointFamilyNonanticipatingFiltrationV1GenericV1
    {E : Type} [MeasurableSpace E] [Nonempty E]
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) P)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P Pi)
    (hN : ∀ w, N.N w = (poissonRandomMeasure K Z w).restrict (Ici (0 : ℝ) ×ˢ univ)) :
    ∃ F : Filtration NNReal inferInstance,
      (∀ (u v : NNReal) (B : Set E), u ≤ v → MeasurableSet B → ProbabilityTheory.Indep (MeasurableSpace.comap (fun w => N.N w (Set.Ioc (u : Real) (v : Real) ×ˢ B)) inferInstance) (F u) P) ∧
      ∀ t : NNReal, F t = prmEvalSigma K Z ((volume : Measure ℝ).prod Pi) (Iic (t : ℝ) ×ˢ univ) := by
  sorry
