-- Prove2me | Theorems.hex_b1.hex_cb.Thm_equalLawMonotoneRealPairHasCanonicalStoppedProductV1
-- name    : equalLawMonotoneRealPairHasCanonicalStoppedProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:54:41.647005+00:00
-- url     : https://prove2.me/theorems/b1cb2829-cf56-5b5d-b3ed-0032b42c2a1d
-- title:
--   Canonical independently killed product for equal-law monotone pairs
-- statement:
--   Suppose a nonnegative process pair with independent lifetime has the same whole-path law, after real coercion, as a coordinatewise monotone and right-continuous real pair. Then the law of the pair stopped at the lifetime equals the law of the real pair with an independent copy of that lifetime, coerced to nonnegative values before death and set to top afterward. This canonical product construction is measurable, preserves lifetime tails, and has coordinatewise monotone stopped paths determined by their right envelopes almost surely.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_6f.hex_c1.Thm_independentLifetimeProductPreservesWholeStoppedLawV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.MeasureTheory.Measure.Prod

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem equalLawMonotoneRealPairHasCanonicalStoppedProductV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : NNReal → Ω → NNReal × NNReal)
    (R S : NNReal → Γ → ℝ)
    (E : Ω → WithTop NNReal) (hE : Measurable E)
    (hY : ∀ t, Measurable (Y t)) (hR : ∀ t, Measurable (R t)) (hS : ∀ t, Measurable (S t))
    (hInd : IndepFun E (fun w t => Y t w) P)
    (hReg : ∀ᵐ w ∂Q, Monotone (fun t => R t w) ∧ Monotone (fun t => S t w) ∧
      ∀ t, ContinuousWithinAt (fun u => R u w) (Ici t) t ∧
        ContinuousWithinAt (fun u => S u w) (Ici t) t)
    (hLaw : P.map (fun w t => (((Y t w).1:ℝ),((Y t w).2:ℝ))) =
      Q.map (fun w t => (R t w,S t w))) :
    let mu := P.map E
    let C (z : Γ × WithTop NNReal) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < z.2 then
        (((R t z.1).toNNReal:WithTop NNReal),((S t z.1).toNNReal:WithTop NNReal)) else (⊤,⊤)
    IsProbabilityMeasure mu ∧ Measurable C ∧
    (∀ t : NNReal, mu (Ioi (t:WithTop NNReal)) = P {w | (t:WithTop NNReal) < E w}) ∧
    P.map (fun w (t : NNReal) => if (t:WithTop NNReal) < E w then
        (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤)) =
      (Q.prod mu).map C ∧
    (∀ᵐ z ∂(Q.prod mu),
      Monotone (fun t => (C z t).1) ∧ Monotone (fun t => (C z t).2) ∧
      (∀ s, (C z s).1 = ⨅ t : NNReal, if s < t then (C z t).1 else ⊤) ∧
      (∀ s, (C z s).2 = ⨅ t : NNReal, if s < t then (C z t).2 else ⊤)) := by sorry
