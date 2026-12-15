-- Prove2me | Theorems.hex_88.hex_b7.Thm_Erdos128_not_denseOnHalves_of_hom_cycleGraph
-- name    : Erdos128.not_denseOnHalves_of_hom_cycleGraph
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:33.642945+00:00
-- url     : https://prove2.me/theorems/88b7701b-e3bc-5d20-8a06-42d4c1e6c2a1
-- title:
--   The blow-up case of Erdős Problem 128
-- statement:
--   **The blow-up case of Erdős Problem 128.** A graph with a homomorphism to `C₅` (a subgraph of a blow-up of `C₅`, with any class sizes) is never dense on halves: some set of at least `⌊n/2⌋` vertices spans at most `n²/50` edges.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Blowup.lean#L187-L200

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.not_denseOnHalves_of_hom_cycleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5) : ¬ DenseOnHalves G := by sorry
