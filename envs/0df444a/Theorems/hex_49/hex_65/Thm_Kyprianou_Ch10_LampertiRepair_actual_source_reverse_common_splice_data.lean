-- Prove2me | Theorems.hex_49.hex_65.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_common_splice_data
-- name    : Kyprianou.Ch10.LampertiRepair.actual_source_reverse_common_splice_data
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:22:11.053886+00:00
-- url     : https://prove2.me/theorems/49656ca7-0cd9-5b2c-8298-f56c39dd5d00
-- title:
--   The original source yields a jointly measurable positive-start reverse splice with its exact history tests
-- statement:
--   Choose a common jointly measurable reverse population and clock, preserving the original stopping-time states and normalized compensators on all earlier events.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_source_reverse_common_splice_data {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) (x : Time) (hx : 0 < x)
    (F : Filtration Time m) (hF : ∀ a, F a = naturalPast Y a)
    (θ : Mass → Ω → Mass) (hθ : ∀ a, IsStoppingTime F.rightCont (θ a))
    (hθEq : ∀ᵐ w ∂Y.law x, ∀ a, θ a w = Clock.inverse (Clock.occupation Y.process w) a)
    (hθMono : ∀ w, Monotone (fun a => θ a w))
    (hNorm : ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
      ∀ A : Set Ω, MeasurableSet[(hθ (a : Mass)).measurableSpace] A →
      let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
      let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w
        else Clock.occupation Y.process w (e w).toNNReal
      let U (s : Mass) (w : Ω) := if θ s w = ⊤ then 0 else Y.process (θ s w).toNNReal w
      let S (v : Time) (w : Ω) := (expNegMass q (U v w)).toReal -
        Mechanism.psi T q * ∫ s in Ioc (0 : ℝ) (min (v : Mass) (L w)).toReal,
          (expNegMass q (U (ENNReal.ofReal s) w)).toReal
      (∫ w in A, S a w ∂Y.law x) = ∫ w in A, S b w ∂Y.law x) :
    ∃ (G : Filtration Time m) (V V' : Time → Ω → Mass) (L L₀ : Ω → Mass) (Z : Ω → Bool),
      Measurable (fun u : Time × Ω => V u.1 u.2) ∧ Measurable L₀ ∧
      (∀ a, Measurable[G a] (V' a)) ∧ (∀ a, V' a =ᵐ[Y.law x] V a) ∧
      (∀ w, V 0 w = (x : Mass)) ∧
      (∀ w, L₀ w = if Z w then L w else ⊤) ∧
      (∀ w (t : Time), (t : Mass) < L w → V t w ≠ 0 ∧ V t w ≠ ⊤) ∧
      (∀ w (t : Time), L w ≤ (t : Mass) → V t w = if Z w then 0 else ⊤) ∧
      (∀ w (t : Time), L₀ w ≠ ⊤ → V t w ≠ ⊤) ∧
      (∀ w (a b : Time), a ≤ b → V a w = ⊤ → V b w = ⊤) ∧
      (∀ a : Time, ∃ D : Set Ω, MeasurableSet[G a] D ∧
        ∀ᵐ w ∂Y.law x, w ∈ D ↔ (a : Mass) ≤ L₀ w) ∧
      (∀ᵐ w ∂Y.law x,
        (∀ t : Time,
          let a := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
          V t w = if a = ⊤ then 0 else Y.process a.toNNReal w) ∧
        let e := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
        L w = (if e = ⊤ then Progeny.total Y.process w else Clock.occupation Y.process w e.toNNReal) ∧
        (Z w = true ↔ ¬ (e ≠ ⊤ ∧ Y.process e.toNNReal w = ⊤))) ∧
      ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
        ∀ A : Set Ω, MeasurableSet[G a] A →
        let S (v : Time) (w : Ω) :=
          (expNegMass q (V v w)).toReal - Mechanism.psi T q *
            ∫ u in (0:ℝ)..(min (v : Mass) (L w)).toReal,
              (expNegMass q (V (Real.toNNReal u) w)).toReal
        (∫ w in A, S b w ∂Y.law x) = ∫ w in A, S a w ∂Y.law x := by
  sorry
