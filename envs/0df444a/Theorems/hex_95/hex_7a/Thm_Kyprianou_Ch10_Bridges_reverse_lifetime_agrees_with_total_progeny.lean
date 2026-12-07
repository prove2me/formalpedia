-- Prove2me | Theorems.hex_95.hex_7a.Thm_Kyprianou_Ch10_Bridges_reverse_lifetime_agrees_with_total_progeny
-- name    : Kyprianou.Ch10.Bridges.reverse_lifetime_agrees_with_total_progeny
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:49:17.928535+00:00
-- url     : https://prove2.me/theorems/957a704a-c349-5f38-a202-2555f6335b23
-- title:
--   The actual reverse path law identifies the total-progeny lifetime
-- statement:
--   Compare only finite levels. The killed driver is present below its lifetime, while the inverse occupation clock is finite below total progeny. At those inverse times require finite observed population; the matched cemetery events identify the two extended lifetimes.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.reverse_lifetime_agrees_with_total_progeny {ΩY ΩX : Type} [MeasurableSpace ΩY]
    (Y : CSBPRaw ΩY) (X : Time → ΩX → ℝ) (ωY : ΩY) (ωX : ΩX)
    (life : ΩX → Mass)
    (hm : Measurable (fun s : ℝ => Y.process s.toNNReal ωY))
    (hfinite : ∀ u : Time, (u : Mass) < Progeny.total Y.process ωY →
      Y.process (Clock.inverse (Clock.occupation Y.process ωY) (u : Mass)).toNNReal ωY ≠ ⊤)
    (hmatch : ∀ u : Time, Killing.atLifetime X life u ωX = lampertiReverse Y ωY u) :
    life ωX = Progeny.total Y.process ωY := by sorry
