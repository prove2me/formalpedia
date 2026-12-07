-- Prove2me | Theorems.hex_b6.hex_83.Thm_Kyprianou_Ch10_LampertiRepair_actual_normalized_reverse_splice_has_compensated_law
-- name    : Kyprianou.Ch10.LampertiRepair.actual_normalized_reverse_splice_has_compensated_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:54:12.374943+00:00
-- url     : https://prove2.me/theorems/b683b1b3-9434-54a6-93dd-c805fb6a2de0
-- title:
--   The actual normalized reverse splice has the compensated path law
-- statement:
--   Combine the original compensated expectation on the early clock event with the shifted independent killed-copy section on late cylinder events; extend from cylinders to the complete observed history.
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

theorem Kyprianou.Ch10.LampertiRepair.actual_normalized_reverse_splice_has_compensated_law {Ω ξ : Type} [m : MeasurableSpace Ω] [MeasurableSpace ξ] [Nonempty ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration Time m)
    (U U' : Time → Ω → Mass) (hU : Measurable (fun u : Time × Ω => U u.1 u.2))
    (hU' : ∀ t, Measurable[F t] (U' t)) (hVersions : ∀ t, U' t =ᵐ[P] U t)
    (L L₀ : Ω → Mass) (Z : Ω → Bool) (hL₀ : Measurable L₀)
    (hClock : ∀ w, L₀ w = if Z w then L w else ⊤)
    (hFreeze : ∀ w (t : Time), L w ≠ ⊤ → L w ≤ (t : Mass) →
      U t w = if Z w then 0 else ⊤)
    (hZero : ∀ w (t : Time), L₀ w ≠ ⊤ → U t w ≠ ⊤)
    (hCem : ∀ w (s t : Time), s ≤ t → U s w = ⊤ → U t w = ⊤)
    (hPast : ∀ a : Time, ∃ D : Set Ω, MeasurableSet[F a] D ∧
      ∀ᵐ w ∂P, w ∈ D ↔ (a : Mass) ≤ L₀ w)
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (hI : IndependentKilling X ζ) (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (hOrig : ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
      ∀ A : Set Ω, MeasurableSet[F a] A →
      let S (v : Time) (w : Ω) :=
        (expNegMass q (U v w)).toReal - Mechanism.psi T q *
          ∫ u in (0:ℝ)..(min (v : Mass) (L w)).toReal,
            (expNegMass q (U (Real.toNNReal u) w)).toReal
      (∫ w in A, S b w ∂P) = ∫ w in A, S a w ∂P) :
    let Q := X.law 0
    let V (t : Time) (p : Ω × ξ) :=
      if L₀ p.1 < (t : Mass) then
        let d := t - (L₀ p.1).toNNReal
        encodeKilled (Killing.atLifetime X.path ζ d p.2)
      else
        if U t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((U t p.1).toReal,0)
    Measurable (fun u : Time × (Ω × ξ) => V u.1 u.2) ∧
    (∀ t p, (V t p).2 = 0 ∨ V t p = (0,1)) ∧
    (∀ a b : Time, a ≤ b → {p | (V b p).2 = 0} ⊆ {p | (V a p).2 = 0}) ∧
    ∀ a q : Time, 0 < q → ∀ A : Set (Ω × ξ),
      MeasurableSet[MeasurableSpace.comap
        (fun p : Ω × ξ => fun i : {i : Time // i ≤ a} => V i.1 p) inferInstance] A →
      let H (u : ℝ × (Ω × ξ)) :=
        if (V (Real.toNNReal u.1) u.2).2 = 0 then
          Real.exp (-((q : ℝ) * (V (Real.toNNReal u.1) u.2).1)) else 0
      (∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod ((P.prod Q).restrict A))) ∧
      (∀ t : ℝ, Integrable (fun p => H (t,p)) ((P.prod Q).restrict A)) ∧
      (∀ s ≥ (a : ℝ),
        (∫ p in A, H (s,p) - Mechanism.psi T q * (∫ t in (a : ℝ)..s, H (t,p)) ∂(P.prod Q)) =
          ∫ p in A, H (a,p) ∂(P.prod Q)) := by
  sorry
