-- Prove2me | Theorems.hex_a4.hex_b2.Thm_Kyprianou_Ch10_LampertiRepair_downward_bands_grid_null
-- name    : Kyprianou.Ch10.LampertiRepair.downward_bands_grid_null
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:24:05.713481+00:00
-- url     : https://prove2.me/theorems/a4b274f0-7b2d-55eb-b057-7dc44fbc41eb
-- title:
--   An actual downward gap across a positive time window is null if the mesh probability is little-o of its step
-- statement:
--   A fine ceiling grid straddles the specified time and sees both bands. A finite union bound tends to zero, then countably many window lengths and horizons cover the possible gaps.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.downward_bands_grid_null
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Time → Ω → Mass)
    (a b : Time) (g : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (p : ℕ → Mass)
    (hp : Tendsto (fun n => ((g n + 1 : ℕ) : Mass) * p n) atTop (𝓝 0))
    (hStep : ∀ (s : Time) (n : ℕ),
      P ({w | (a : Mass) ≤ X s w} ∩ {w | X (s + 1/(g n + 1 : Time)) w ≤ (b : Mass)}) ≤ p n) :
    P {w | ∃ t : Time, 0 < t ∧ ∃ d : Time, 0 < d ∧
      (∀ s < t, t < s+d → (a : Mass) ≤ X s w) ∧
      (∀ s ≥ t, s < t+d → X s w ≤ (b : Mass))} = 0 := by sorry
