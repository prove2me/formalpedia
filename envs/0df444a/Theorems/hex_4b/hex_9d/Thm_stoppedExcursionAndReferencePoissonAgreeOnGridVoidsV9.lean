-- Prove2me | Theorems.hex_4b.hex_9d.Thm_stoppedExcursionAndReferencePoissonAgreeOnGridVoidsV9
-- name    : stoppedExcursionAndReferencePoissonAgreeOnGridVoidsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:00:57.706046+00:00
-- url     : https://prove2.me/theorems/4b9d6d91-2a1d-5fe1-bd71-585550ae8054
-- title:
--   Excursion windows and their reference Poisson measure have the same grid void probabilities
-- statement:
--   On each equal grid, joint void tests with arbitrary finite-intensity mark classes per cell have the same probabilities for the normalized stopped excursions and the Poisson random measure with the inferred intensity.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_19.hex_0d.Thm_stoppedExcursionEqualGridJointVoidFactorizationV9
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false


open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal

theorem stoppedExcursionAndReferencePoissonAgreeOnGridVoidsV9
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (ν : Measure ExcursionMarkV2) [SigmaFinite ν]
    (config' : Ω' → Measure (NNReal × ExcursionMarkV2))
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P'
      ((Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))).prod ν) config')
    (d : NNReal) (B : Nat → Set ExcursionMarkV2)
    (hB : ∀ i, MeasurableSet (B i)) (hν : ∀ i, ν (B i) ≠ ⊤) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    (∀ i, Q d {w | config w {a : E | a.1 ≤ d ∧ a.2 ∈ B i} = 0} =
      ENNReal.ofReal (Real.exp (-(ν (B i)).toReal*(d:ℝ)))) →
    ∀ n : Nat,
      Q ((n:NNReal)*d) {w | ∀ i ∈ Finset.range n,
        config w (Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ B i) = 0} =
      P' {w | ∀ i ∈ Finset.range n,
        config' w (Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d) ×ˢ B i) = 0} := by sorry
