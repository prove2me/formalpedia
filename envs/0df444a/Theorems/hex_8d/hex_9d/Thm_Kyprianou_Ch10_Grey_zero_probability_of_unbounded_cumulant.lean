-- Prove2me | Theorems.hex_8d.hex_9d.Thm_Kyprianou_Ch10_Grey_zero_probability_of_unbounded_cumulant
-- name    : Kyprianou.Ch10.Grey.zero_probability_of_unbounded_cumulant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:52:09.287895+00:00
-- url     : https://prove2.me/theorems/8d9d989d-3b20-551f-9a3a-e16bcdc5605b
-- title:
--   An unbounded Laplace cumulant rules out zero population at the observation time
-- statement:
--   The affine Laplace identity converges to zero when the cumulant grows unboundedly and the initial mass is positive. Uniqueness of the Laplace limit identifies the probability of zero population.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.zero_probability_of_unbounded_cumulant {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : Time → ℝ) (x t : Time) (hx : 0 < x)
    (hn : ∀ θ, 0 ≤ u θ)
    (hL : ∀ θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u θ)) (x : Mass))
    (hU : Tendsto u atTop atTop) :
    Y.law x {w | Y.process t w = 0} = 0 := by sorry
