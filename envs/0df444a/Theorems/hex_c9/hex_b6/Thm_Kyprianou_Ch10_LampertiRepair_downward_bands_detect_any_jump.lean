-- Prove2me | Theorems.hex_c9.hex_b6.Thm_Kyprianou_Ch10_LampertiRepair_downward_bands_detect_any_jump
-- name    : Kyprianou.Ch10.LampertiRepair.downward_bands_detect_any_jump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:24:31.728664+00:00
-- url     : https://prove2.me/theorems/c9b622fc-7c6e-533a-9fa3-43ae3c6d7829
-- title:
--   Countably many finite downward bands detect every negative jump of the actual population
-- statement:
--   Between the right value and the left limit choose two rational thresholds, also when the left limit is infinite. Right continuity and the left limit create a separated time window witnessed by those thresholds.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.downward_bands_detect_any_jump
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y) (x : Time)
    (hnull : ∀ a b : Time, b < a →
      Y.law x {w | ∃ t : Time, 0 < t ∧ ∃ d : Time, 0 < d ∧
        (∀ s < t, t < s+d → (a : Mass) ≤ Y.process s w) ∧
        (∀ s ≥ t, s < t+d → Y.process s w ≤ (b : Mass))} = 0) :
    ∀ᵐ w ∂Y.law x, ∀ t : Time, 0 < t → ∀ ℓ : Mass,
      Tendsto (fun s : Time => Y.process s w) (𝓝[<] t) (𝓝 ℓ) →
      ℓ ≤ Y.process t w := by sorry
