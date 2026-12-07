-- Prove2me | Theorems.hex_94.hex_70.Thm_Kyprianou_Ch10_LampertiRepair_population_endpoints_absorbing_from_actual_cumulant
-- name    : Kyprianou.Ch10.LampertiRepair.population_endpoints_absorbing_from_actual_cumulant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:30:38.664894+00:00
-- url     : https://prove2.me/theorems/9470d046-da2e-5e1a-87a9-28da63cfa1f6
-- title:
--   Zero and infinity are absorbing at every time of the population path
-- statement:
--   The actual affine Laplace law controls two boundary rewards. Compact time intervals bound the positive cumulant, and countable first observations establish absorption at arbitrary times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.population_endpoints_absorbing_from_actual_cumulant {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (hC : StageDPathwise.HasAlmostSureCadlag Y) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hLap : ∀ x t θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (hPos : ∀ s ≥ 0, 0 < u s 1)
    (x : Time) (infinity : Bool) :
    let a : Mass := if infinity then ⊤ else 0
    ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t → Y.process s w = a → Y.process t w = a := by sorry
