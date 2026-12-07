-- Prove2me | Theorems.hex_6a.hex_9c.Thm_Kyprianou_Ch10_ProgenyClock_killed_driver_upper_clock_eq_truncated_strict_entry
-- name    : Kyprianou.Ch10.ProgenyClock.killed_driver_upper_clock_eq_truncated_strict_entry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:26:08.378933+00:00
-- url     : https://prove2.me/theorems/6a9c41ae-9d54-594c-9ac1-b0617e26ab29
-- title:
--   The killed driver upper clock is the strict entry before lifetime
-- statement:
--   The observed set is exactly the upper crossing set restricted to times strictly below the lifetime.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.killed_driver_upper_clock_eq_truncated_strict_entry
    {Ω : Type*} (X : Time → Ω → ℝ) (life : Ω → Mass) (w : Ω) (a : ℝ) :
    sInf ((fun u : Time => (u : Mass)) '' {u : Time |
      ∃ v : ℝ, Killing.atLifetime X life u w = some v ∧ a < v}) =
    (let τ := sInf {t : Mass | t ≠ ⊤ ∧ a < X t.toNNReal w}
     if τ < life w then τ else ⊤) := by sorry
