-- Prove2me | Theorems.hex_d0.hex_9f.Thm_Erdos111Bridge_hG_le_h
-- name    : Erdos111Bridge.hG_le_h
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:35.738543+00:00
-- url     : https://prove2.me/theorems/d09fd6d7-b003-56de-b57a-edc072c0c68e
-- title:
--   formal-conjectures' hG G n is at most Plasma's h G n, for n ≥ 1
-- statement:
--   formal-conjectures' `hG G n` is at most Plasma's `h G n`, for `n ≥ 1`.
--
--   _Role:_ part of a Lean bridge showing that two Lean statements of Erdős Problem 111 (erdosproblems.com/111) are equivalent: the formal-conjectures statement (namespace FC) and the statement of Plasma AI's Lean proof (namespace Plasma, github.com/plasma-ai/erdos-111). The definitions are copied from both (Apache 2.0); Plasma's proof itself is not included. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem111/Erdos111/Bridge.lean#L211-L226

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.hG_le_h (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : hG G n ≤ h G n := by sorry
