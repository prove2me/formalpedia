-- Prove2me | Theorems.hex_ca.hex_c0.Thm_Erdos128_induce_edgeSet_ncard_le_mul
-- name    : Erdos128.induce_edgeSet_ncard_le_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:30.261534+00:00
-- url     : https://prove2.me/theorems/cac0c34b-cccd-5cc3-be1a-162894da55bd
-- title:
--   If every edge of G inside S joins a vertex of T to a vertex of Y, then S spans at most |T|·|Y| edges
-- statement:
--   If every edge of `G` inside `S` joins a vertex of `T` to a vertex of `Y`, then `S` spans at most `|T|·|Y|` edges.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Blowup.lean#L54-L72

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.induce_edgeSet_ncard_le_mul {V : Type*} {G : SimpleGraph V} {S T Y : Set V}
    (hT : T.Finite) (hY : Y.Finite)
    (h : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → p ∈ T ∧ q ∈ Y ∨ p ∈ Y ∧ q ∈ T) :
    (G.induce S).edgeSet.ncard ≤ T.ncard * Y.ncard := by sorry
