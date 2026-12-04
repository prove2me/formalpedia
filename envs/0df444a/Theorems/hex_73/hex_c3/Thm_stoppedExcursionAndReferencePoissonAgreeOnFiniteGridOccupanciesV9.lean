-- Prove2me | Theorems.hex_73.hex_c3.Thm_stoppedExcursionAndReferencePoissonAgreeOnFiniteGridOccupanciesV9
-- name    : stoppedExcursionAndReferencePoissonAgreeOnFiniteGridOccupanciesV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:00:57.850495+00:00
-- url     : https://prove2.me/theorems/73c3f39d-90e6-5a86-b473-24be4a203e59
-- title:
--   Normalized excursion and reference Poisson grid occupancy laws agree
-- statement:
--   For any finite equal grid and any finite collection of measurable mark tests in one lifetime band, the joint cell-and-mark occupancy law of the normalized excursion process equals that of the reference Poisson random measure.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_04.hex_2f.Thm_finiteOccupancyLawDeterminedByJointVoidsV9
import Theorems.hex_19.hex_0d.Thm_stoppedExcursionEqualGridJointVoidFactorizationV9
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false


open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal

theorem stoppedExcursionAndReferencePoissonAgreeOnFiniteGridOccupanciesV9
    {Ω Ω' J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite J]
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
    (d : NNReal) (n : Nat) (B : J → Set ExcursionMarkV2)
    (hB : ∀ j, MeasurableSet (B j))
    (D : Set ExcursionMarkV2) (hBD : ∀ j, B j ⊆ D) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    let cell (i : Fin n) := Ioc ((i.val:NNReal)*d) (((i.val+1:Nat):NNReal)*d)
    (∀ U : Set ExcursionMarkV2, MeasurableSet U → U ⊆ D →
      ν U ≠ ⊤ ∧ Q d {w | config w {a : E | a.1 ≤ d ∧ a.2 ∈ U} = 0} =
        ENNReal.ofReal (Real.exp (-(ν U).toReal*(d:ℝ)))) →
    Measure.map (fun w (a : Fin n × J) => decide (config w (cell a.1 ×ˢ B a.2) ≠ 0))
        (Q ((n:NNReal)*d)) =
      Measure.map (fun w (a : Fin n × J) => decide (config' w (cell a.1 ×ˢ B a.2) ≠ 0)) P' := by sorry
