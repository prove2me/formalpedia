-- Prove2me | Theorems.hex_83.hex_a6.Thm_commonAscendingRenewalUnitTimeBandPositiveFiniteV1
-- name    : commonAscendingRenewalUnitTimeBandPositiveFiniteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:14:22.087291+00:00
-- url     : https://prove2.me/theorems/83a6c077-6267-5d59-bd4f-bac04ce63e5d
-- title:
--   The unit chronological-time renewal band is positive and finite
-- statement:
--   For any positive height bound the genuine bivariate killed ascending renewal measure restricted to chronological times between zero and one has strictly positive and finite mass.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Mathlib.MeasureTheory.Measure.Restrict
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem commonAscendingRenewalUnitTimeBandPositiveFiniteV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (E : Ω → WithTop NNReal)
    (hZ : Kyprianou.Ch06.IsBivariateSubordinator P Z)
    (hEm : Measurable E) (hE : P {w | (0:WithTop NNReal) < E w} = 1)
    (U : Measure (NNReal × ℝ))
    (hModel : Kyprianou.Ch05.IsBivariateKilledPotential P
      (fun s w => ((Z s w).1:ℝ)) (fun s w => ((Z s w).2:ℝ)) E
        (U.map (fun u => ((u.1:ℝ),u.2))))
    (hTilt : (∫⁻ z : NNReal × ℝ,
      ENNReal.ofReal (Real.exp (-(z.1:ℝ))) ∂U) < ⊤) :
    let V := (U.restrict (Prod.fst ⁻¹' Icc (0:NNReal) 1)).map Prod.snd
    ∀ x : ℝ, 0 < x → V (Icc 0 x) ≠ 0 ∧ V (Icc 0 x) ≠ ⊤ := by sorry
