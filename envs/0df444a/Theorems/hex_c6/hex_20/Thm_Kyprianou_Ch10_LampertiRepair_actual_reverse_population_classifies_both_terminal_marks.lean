-- Prove2me | Theorems.hex_c6.hex_20.Thm_Kyprianou_Ch10_LampertiRepair_actual_reverse_population_classifies_both_terminal_marks
-- name    : Kyprianou.Ch10.LampertiRepair.actual_reverse_population_classifies_both_terminal_marks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:54:11.859313+00:00
-- url     : https://prove2.me/theorems/c6205ffa-86b4-57db-8154-6051f086d429
-- title:
--   The actual reverse population is positive finite up to its terminal mark and stays there
-- statement:
--   Separate finite physical contact from infinite physical lifetime. The inverse clock retains the correct zero or cemetery terminal mark; its zero set determines the unique zero continuation time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_reverse_population_classifies_both_terminal_marks {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hMeas : Measurable (fun t : Time => Y t w))
    (hRC : ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (hAbs : ∀ s t : Time, s ≤ t → (Y s w = 0 ∨ Y s w = ⊤) → Y t w = Y s w)
    (hBand : ∀ b : Time,
      (∀ s ≤ b, Y s w ≠ 0 ∧ Y s w ≠ ⊤) →
        ∃ d D : Time, 0 < d ∧ d ≤ D ∧ ∀ s ≤ b, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass)) :
    let A := Clock.occupation Y w
    let e := sInf {t : Mass | t ≠ ⊤ ∧ (Y t.toNNReal w = 0 ∨ Y t.toNNReal w = ⊤)}
    let L := if e = ⊤ then Progeny.total Y w else A e.toNNReal
    let kill := e ≠ ⊤ ∧ Y e.toNNReal w = ⊤
    let U (s : Time) := let θ := Clock.inverse A (s : Mass)
      if θ = ⊤ then 0 else Y θ.toNNReal w
    (∀ s : Time, (s : Mass) < L → U s ≠ 0 ∧ U s ≠ ⊤) ∧
    (∀ s : Time, L ≤ (s : Mass) → U s = if kill then ⊤ else 0) ∧
    (∀ s : Time, U s = 0 ↔ ¬ kill ∧ L ≤ (s : Mass)) := by sorry
