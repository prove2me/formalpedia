-- Prove2me | Theorems.hex_ce.hex_bc.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_valid
-- name    : NetworkEquilibriumCLS.LinearNash.Grid.grid_valid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:25.070148+00:00
-- url     : https://prove2.me/theorems/cebce476-dd60-4f62-9d2a-aa48e23dc4ce
-- title:
--   The grid congestion network is a valid acyclic simple network
-- statement:
--   Let $G$ be a binary-action network coordination game with $N\ge1$ players and payoff entries in $[0,1]$, and let $\mathcal N(G)$ be the grid congestion network of Section 5 (definition `NetworkEquilibriumCLS_LinearNash_GridNet`). Then
--
--   1. $\mathcal N(G)$ is a valid linear network congestion game: it has a player and a vertex, every coefficient $\alpha_e$ is nonnegative, and every player has a simple path from its source to its sink;
--   2. $\mathcal N(G)$ is acyclic;
--   3. $\mathcal N(G)$ has no parallel edges.
--
--   These are the structural promises of the acyclic hardness problem, verified for the instance produced by the reduction.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 5.1, pp.14-16; Theorem 5.1 (p.14) 'even on an unweighted directed acyclic network'; construction pp.14-15

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet

open NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.Grid.grid_valid :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N), CoordinationValid G →
      NetworkValid (Grid.gridNet G) ∧ NetworkDAG (Grid.gridNet G) ∧ NetworkSimple (Grid.gridNet G) := by sorry
