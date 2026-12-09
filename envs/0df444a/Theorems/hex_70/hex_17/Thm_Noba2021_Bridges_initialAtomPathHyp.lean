-- Prove2me | Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
-- name    : Noba2021.Bridges.initialAtomPathHyp
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:12:59.381112+00:00
-- url     : https://prove2.me/theorems/70174bbe-6475-5894-8e7d-e31a4629631c
-- title:
--   Càdlàg extension with an initial reserve atom
-- statement:
--   Set the real-time extension to zero at negative times; at nonnegative times it equals the given reserve plus input, allowing an arbitrary initial reserve.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.Tactic
open Set Filter Topology ProbabilityTheory
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.initialAtomPathHyp (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (x a : ℝ) (ha : 0 < a) :
    PathHyp (fun t : ℝ => if t < 0 then 0 else x + X t.toNNReal) a := by sorry
