-- Prove2me | Theorems.hex_92.hex_a8.Thm_Erdos111Bridge_h_le_hG
-- name    : Erdos111Bridge.h_le_hG
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:34.365541+00:00
-- url     : https://prove2.me/theorems/92a889ee-4b07-58ce-ba85-dc06822157f8
-- title:
--   Plasma's h G n is at most formal-conjectures' hG G n, for n ≥ 1
-- statement:
--   Plasma's `h G n` is at most formal-conjectures' `hG G n`, for `n ≥ 1`.
--
--   _Role:_ part of a Lean bridge showing that two Lean statements of Erdős Problem 111 (erdosproblems.com/111) are equivalent: the formal-conjectures statement (namespace FC) and the statement of Plasma AI's Lean proof (namespace Plasma, github.com/plasma-ai/erdos-111). The definitions are copied from both (Apache 2.0); Plasma's proof itself is not included. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem111/Erdos111/Bridge.lean#L228-L245

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.h_le_hG (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : h G n ≤ hG G n := by sorry
