-- Prove2me | Theorems.hex_bd.hex_ff.Thm_Erdos128_statement_of_hom_cycleGraph_case
-- name    : Erdos128.statement_of_hom_cycleGraph_case
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:46.712801+00:00
-- url     : https://prove2.me/theorems/bdffaf79-d4a8-5932-89d6-414cd3b992ab
-- title:
--   Corollary
-- statement:
--   **Corollary.** A counterexample to Erdős Problem 128 admits no homomorphism to `C₅`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Blowup.lean#L210-L213

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.statement_of_hom_cycleGraph_case :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DenseOnHalves G → IsEmpty (G →g cycleGraph 5) := by sorry
