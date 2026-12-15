-- Prove2me | Theorems.hex_4c.hex_09.Thm_Erdos111Bridge_bipartizationNumber_le
-- name    : Erdos111Bridge.bipartizationNumber_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:35.936784+00:00
-- url     : https://prove2.me/theorems/4c0994a2-e031-5e49-aa68-a4faf80b3938
-- title:
--   Deleting edges inside H can only be cheaper than deleting edges inside the induced graph on its vertex set
-- statement:
--   Deleting edges inside `H` can only be cheaper than deleting edges inside the induced graph on its vertex set.
--
--   _Role:_ part of a Lean bridge showing that two Lean statements of Erdős Problem 111 (erdosproblems.com/111) are equivalent: the formal-conjectures statement (namespace FC) and the statement of Plasma AI's Lean proof (namespace Plasma, github.com/plasma-ai/erdos-111). The definitions are copied from both (Apache 2.0); Plasma's proof itself is not included. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem111/Erdos111/Bridge.lean#L116-L140

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}

theorem Erdos111Bridge.bipartizationNumber_le (H : G.Subgraph) (hfin : H.verts.Finite) :
    bipartizationNumber H ≤ bipartiteDistance (G.induce H.verts) := by sorry
