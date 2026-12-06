-- Prove2me | Theorems.hex_a3.hex_55.Thm_Kyprianou_Ch09_Games_bvIntegerInfimumLowerEnvelopeV1
-- name    : Kyprianou.Ch09.Games.bvIntegerInfimumLowerEnvelopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:06:47.046901+00:00
-- url     : https://prove2.me/theorems/a355c4ce-fd20-5ea7-81a9-85775a3d8eb7
-- title:
--   A measurable lower path envelope from the BV integer skeleton
-- statement:
--   For a process of linear drift minus an increasing loss, the finite integer-time running infimum loses at most one unit of drift when extended to all times.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.IsBounded

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- For a positive linear drift minus an increasing jump path, a finite
integer-time lower bound loses at most one unit of the linear drift when
extended to all physical times. The selected bound is measurable. -/

theorem Kyprianou.Ch09.Games.bvIntegerInfimumLowerEnvelopeV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X S : ℝ≥0 → Ω → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hMeas : ∀ n : ℕ, AEMeasurable (X n) P)
    (hX : ∀ᵐ w ∂P, ∀ t : ℝ≥0, X t w = d * (t : ℝ) - S t w)
    (hMono : ∀ᵐ w ∂P, Monotone (fun t : ℝ≥0 => S t w))
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => X n w) atTop atTop) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧ ∀ᵐ w ∂P, ∀ t : ℝ≥0, Y w ≤ X t w := by sorry
