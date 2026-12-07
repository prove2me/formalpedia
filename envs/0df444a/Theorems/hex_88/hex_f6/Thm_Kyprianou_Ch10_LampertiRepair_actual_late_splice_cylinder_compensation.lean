-- Prove2me | Theorems.hex_88.hex_f6.Thm_Kyprianou_Ch10_LampertiRepair_actual_late_splice_cylinder_compensation
-- name    : Kyprianou.Ch10.LampertiRepair.actual_late_splice_cylinder_compensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:53:27.04884+00:00
-- url     : https://prove2.me/theorems/88f673a6-3937-50a7-b8d6-ae6da4827407
-- title:
--   Late original splice compensation on each finite cylinder
-- statement:
--   After the clock, express the original cylinder as a genuine independent killed-prefix event. Translate the compensated integral back to the original clock.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_late_splice_cylinder_compensation {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (U : Time → Ω → ℝ × ℝ)
    (L₀ : Ω → Mass) (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (hI : IndependentKilling X ζ) (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (Kreal : Time → Ω → ℝ) (H : ℝ × (Ω × ξ) → ℝ) (q : Time)
    (he : ∀ u : ℝ × (Ω × ξ), H u =
      if L₀ u.2.1 < (Real.toNNReal u.1 : Mass) then
        let t := Real.toNNReal (↑(Real.toNNReal u.1 - (L₀ u.2.1).toNNReal : Time))
        if (t : Mass) < ζ u.2.2 then Real.exp (-((q : ℝ) * X.path t u.2.2)) else 0
      else Kreal (Real.toNNReal u.1) u.2.1)
    (hHslice : ∀ w a b, Integrable (fun u : ℝ × ξ => H (u.1,(w,u.2)))
      ((volume.restrict (Ioc a b)).prod (X.law 0)))
    (a b : Time) (hab : a ≤ b) :
    let Q := X.law 0
    let V (t : Time) (p : Ω × ξ) :=
      if L₀ p.1 < (t : Mass) then encodeKilled
        (Killing.atLifetime X.path ζ (t-(L₀ p.1).toNNReal) p.2)
      else U t p.1
    let M (t : Time) (p : Ω × ξ) := H (t,p) - Mechanism.psi T q *
      (∫ u in (0:ℝ)..(t : ℝ), H (u,p))
    ∀ (I : Finset {r : Time // r ≤ a}) (B : {r : Time // r ≤ a} → Set (ℝ × ℝ)),
      (∀ r, MeasurableSet (B r)) →
      ∀ᵐ w ∂P, L₀ w < (a : Mass) →
        let C := {z : ξ | ∀ r ∈ I, V r.1 (w,z) ∈ B r}
        (∫ z in C,M b (w,z) ∂Q) = ∫ z in C,M a (w,z) ∂Q := by
  sorry
