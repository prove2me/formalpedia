-- Prove2me | Theorems.hex_79.hex_98.Thm_Kyprianou_Ch10_LampertiRepair_forward_absorbing_endpoints_from_clock_geometry
-- name    : Kyprianou.Ch10.LampertiRepair.forward_absorbing_endpoints_from_clock_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:44:20.30701+00:00
-- url     : https://prove2.me/theorems/79984194-4413-56d9-8ace-009dab9803e0
-- title:
--   Forward Lamperti preserves absorption at zero and infinity
-- statement:
--   Before strict passage the true finite observation is positive, while increasing inverse clocks cannot pass the lower endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.forward_absorbing_endpoints_from_clock_geometry {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (kill : Ω → Mass) (w : Ω) (s t : Time) :
    let θ (a : Time) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
    let τ := Levy.firstStrictNegative X.path w
    (∀ a, θ a ≤ τ) →
    (θ s < τ → 0 < X.path (θ s).toNNReal w) →
    (lampertiForward X kill w s = (⊤ : Mass) → lampertiForward X kill w (s+t) = ⊤) ∧
    (lampertiForward X kill w s = 0 → lampertiForward X kill w (s+t) = 0) := by sorry
