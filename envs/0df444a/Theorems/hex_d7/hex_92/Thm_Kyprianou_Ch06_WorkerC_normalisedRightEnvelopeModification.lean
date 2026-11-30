-- Prove2me | Theorems.hex_d7.hex_92.Thm_Kyprianou_Ch06_WorkerC_normalisedRightEnvelopeModification
-- name    : Kyprianou.Ch06.WorkerC.normalisedRightEnvelopeModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:03:31.934014+00:00
-- url     : https://prove2.me/theorems/d79251b3-c189-5531-b713-a61a8b41d5ef
-- title:
--   The dense right envelope is a modification of a consistent bounded-horizon coordinate law
-- statement:
--   Suppose a coordinate law agrees with the laws of all clamped bounded-horizon processes and these have nondecreasing right-continuous scalar paths after a measurable coordinate projection. The global infimum over strictly later dense observations agrees almost surely with the original coordinate at each fixed time.
-- source:
--   Kyprianou (2006), Theorem 6.10; path regularisation of the normalised killed law.

import Theorems.hex_ab.hex_72.Thm_Kyprianou_Ch06_WorkerC_rightEnvelopeLocalEquality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.normalisedRightEnvelopeModification {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (R : NNReal → Measure Omega) (Q : Measure (NNReal → E))
    (Y : NNReal → Omega → E) (hY : ∀ t, Measurable (Y t))
    (f : E → NNReal) (hf : Measurable f)
    (hLaw : ∀ H : NNReal,
      Q.map (fun z t => z (min t H)) =
        (R H).map (fun w t => Y (min t H) w))
    (hGood : ∀ H : NNReal, ∀ᵐ w ∂R H,
      Monotone (fun t => f (Y (min t H) w)) ∧
      ∀ t, ContinuousWithinAt (fun u => f (Y (min u H) w)) (Ici t) t)
    (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i, a < d i ∧ d i < b) :
    ∀ t : NNReal,
      (fun z => sInf ((fun i => f (z (d i))) '' {i | t < d i}))
        =ᵐ[Q] (fun z => f (z t)) := by
  sorry
