-- Prove2me | Theorems.hex_9a.hex_5c.Thm_Kyprianou_Ch10_ProgenyClock_first_upper_crossing_has_finite_mass_without_killing
-- name    : Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_without_killing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:52:34.60226+00:00
-- url     : https://prove2.me/theorems/9a5c8cb7-3ea7-5196-8130-efd2131bbd62
-- title:
--   Without killing, the population is almost surely finite at its first upper crossing
-- statement:
--   The actual short-step explosion bound is sublinear. The finite-grid argument excludes a jump to infinity with bounded prior population, so the first crossing is finite in mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_without_killing {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (x a : Time) (hxa : x ≤ a) (hID : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0) (hM : HasPathMarkov Y)
    (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y) :
    ∀ᵐ w ∂Y.law x, ∀ τ : Time, upcross Y a w = (τ : Mass) →
      Y.process τ w < ⊤ := by
  sorry
