-- Prove2me | Theorems.hex_6a.hex_78.Thm_Noba2021_Bridges_finitePositiveSimplePoissonReference
-- name    : Noba2021.Bridges.finitePositiveSimplePoissonReference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:34:01.464971+00:00
-- url     : https://prove2.me/theorems/6a78fda1-8364-59be-a1be-914f7289dd74
-- title:
--   Simple finite positive Poisson reference in both time interfaces
-- statement:
--   Construct a compatible finite positive Poisson reference on nonnegative real time and ordinary real time, preserving the same simple locally finite configurations.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Theorems.hex_01.hex_40.Thm_simpleSplitMarkedPoissonReferenceV10
import Theorems.hex_d1.hex_18.Thm_Noba2021_Bridges_abstractPoissonPushforward
import Theorems.hex_83.hex_1c.Thm_Noba2021_Bridges_abstractRealPoissonRandomMeasureAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveSimplePoissonReference (ν : Measure ℝ) (hν : ν (Ioi 0)<⊤) :
    let lam := ν.restrict (Ioi 0)
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    let f : ℝ≥0 × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ≥0 => (x:ℝ)) id
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := mΩ
      ∃ (Q : Measure Ω) (hQ : IsProbabilityMeasure Q) (hlam : IsFiniteMeasure lam),
        letI : IsProbabilityMeasure Q := hQ
        letI : IsFiniteMeasure lam := hlam
        ∃ (N : Ω → Measure (ℝ≥0 × ℝ))
          (K : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} Q lam),
          K.N=(fun ω => (N ω).map f) ∧ Measurable N ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q (τ.prod lam) N ∧
          (∀ᵐ ω ∂Q, ∃ A : Set (ℝ≥0 × ℝ),
            (∀ a∈A, 0<a.1 ∧ 0<a.2) ∧ Set.InjOn Prod.fst A ∧
            (∀ s : ℝ≥0, Set.Finite {p : ℝ≥0 × ℝ | p ∈ A ∧ p.1 ≤ s}) ∧
            N ω=Measure.sum (fun a : A => Measure.dirac a.val)) := by sorry
