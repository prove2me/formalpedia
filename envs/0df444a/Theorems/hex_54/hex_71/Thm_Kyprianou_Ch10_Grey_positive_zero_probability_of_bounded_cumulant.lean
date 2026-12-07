-- Prove2me | Theorems.hex_54.hex_71.Thm_Kyprianou_Ch10_Grey_positive_zero_probability_of_bounded_cumulant
-- name    : Kyprianou.Ch10.Grey.positive_zero_probability_of_bounded_cumulant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:54:54.165423+00:00
-- url     : https://prove2.me/theorems/54714e05-a549-5b51-945c-c499cd632b0f
-- title:
--   A bounded cumulant gives positive zero-population probability
-- statement:
--   The actual Laplace expectations have a strictly positive common lower bound. Transfer it to the large-parameter limit, which is the original probability of zero population.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.positive_zero_probability_of_bounded_cumulant {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → ℝ) (x t : Time) {b : ℝ}
    (hn : ∀ θ, 0 ≤ u θ) (hb : ∀ θ, u θ ≤ b)
    (hL : ∀ θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u θ)) (x : Mass)) :
    0 < Y.law x {w | Y.process t w = 0} := by sorry
