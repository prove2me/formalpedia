-- Prove2me | Theorems.hex_76.hex_52.Thm_WassermanFaust_eq_starGraph_of_sum_eq
-- name    : WassermanFaust.eq_starGraph_of_sum_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:32.164123+00:00
-- url     : https://prove2.me/theorems/765271e9-bacf-56d0-a1d5-18f715eb39d9
-- title:
--   Only the star attains Freeman's bound
-- statement:
--   **Only the star attains Freeman's bound** (for `g ≥ 3`).
--
--   _Role:_ part of a Lean formalisation of results from S. Wasserman and K. Faust, Social Network Analysis: Methods and Applications (1994): Davis's clustering theorems 6.1–6.2, the Cartwright–Harary structure theorem, Flament's triangle criterion, Freeman's degree centralization bound, and the dyad census moments of the Bernoulli random digraph. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Centralization.lean#L90-L121

import Mathlib
import Definitions.hex_f1.hex_a5.Def_WF_Centralization

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem WassermanFaust.eq_starGraph_of_sum_eq (hg : 3 ≤ Fintype.card V)
    (h : degreeSpread G = (Fintype.card V - 1) * (Fintype.card V - 2)) :
    ∃ r, G = starGraph r := by sorry
