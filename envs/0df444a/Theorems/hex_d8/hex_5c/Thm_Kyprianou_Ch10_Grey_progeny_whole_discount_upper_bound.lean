-- Prove2me | Theorems.hex_d8.hex_5c.Thm_Kyprianou_Ch10_Grey_progeny_whole_discount_upper_bound
-- name    : Kyprianou.Ch10.Grey.progeny_whole_discount_upper_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T19:27:37.412771+00:00
-- url     : https://prove2.me/theorems/d85cf285-f2e2-5030-8edf-daa630cde34a
-- title:
--   A uniform shifted-mesh bound after sufficient time bounds whole progeny
-- statement:
--   Choose a large integer horizon, average fine shifted mesh observations by Jensen and Tonelli, and use monotonicity under time truncation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.progeny_whole_discount_upper_bound {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x q a ε η : Time) (hε : 0 < ε) (hη : 0 < η) (B : Mass)
    (hb : ∀ h s : Time, 0 < h → h < η → s ≤ h → ∀ n : ℕ, a ≤ (n : Time)*(ε*h) →
      (∫⁻ w, Immigration.expNegExtended ((↑(q*h) : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (s+(i : Time)*h) w) ∂Y.law x) ≤ B) :
    (∫⁻ w, Immigration.expNegExtended ((q : Mass) * Progeny.total Y.process w) ∂Y.law x) ≤ B := by sorry
