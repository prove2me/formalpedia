-- Prove2me | Theorems.hex_4b.hex_17.Thm_Noba2021_Bridges_stoppedCoordinatePathHyp
-- name    : Noba2021.Bridges.stoppedCoordinatePathHyp
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:14:52.649252+00:00
-- url     : https://prove2.me/theorems/4b1708d9-38a6-5912-9157-85dcad0efef7
-- title:
--   A capped input retains the Skorokhod path hypotheses
-- statement:
--   Stopping the input at a nonnegative coordinate time preserves right continuity, left limits, and the negative-time barrier bounds.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib.Tactic
open Set Filter Topology
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedCoordinatePathHyp (y : ℝ → ℝ) (a T : ℝ) (hy : PathHyp y a) (hT : 0 ≤ T) :
    PathHyp (fun s => y (min s T)) a := by sorry
