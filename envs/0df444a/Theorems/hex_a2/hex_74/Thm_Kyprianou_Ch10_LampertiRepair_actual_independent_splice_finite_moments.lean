-- Prove2me | Theorems.hex_a2.hex_74.Thm_Kyprianou_Ch10_LampertiRepair_actual_independent_splice_finite_moments
-- name    : Kyprianou.Ch10.LampertiRepair.actual_independent_splice_finite_moments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:29:57.451297+00:00
-- url     : https://prove2.me/theorems/a274a5ca-39b5-5d0f-84e0-737d62b0f66f
-- title:
--   The true independent killed-copy splice has finite tested moments on each window
-- statement:
--   Before the splice the population exponential is bounded by one; afterwards the actual killed-copy moment has a uniform exponential bound on each finite interval.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_independent_splice_finite_moments {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Levy.PositiveJumpPaths ξ) (hX : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hT : HasKilledLaplaceExponent X ζ T)
    (L : Ω → Mass) (hL : Measurable L) (K : Time → Ω → ℝ)
    (hK : Measurable (fun u : Time × Ω => K u.1 u.2))
    (hKbound : ∀ t w, K t w ∈ Icc (0:ℝ) 1) (q : Time) :
    let Q := X.law 0
    let H (u : ℝ × (Ω × ξ)) :=
      let t := Real.toNNReal u.1
      if L u.2.1 < (t : Mass) then
        let d := t - (L u.2.1).toNNReal
        if (d : Mass) < ζ u.2.2 then Real.exp (-((q : ℝ) * X.path d u.2.2)) else 0
      else K t u.2.1
    Measurable H ∧ (∀ t, Integrable (fun p => H (t,p)) (P.prod Q)) ∧
      (∀ a b : ℝ, Integrable H ((volume.restrict (Ioc a b)).prod (P.prod Q))) ∧
      (∀ w a b, Integrable (fun u : ℝ × ξ => H (u.1,(w,u.2)))
        ((volume.restrict (Ioc a b)).prod Q)) := by sorry
