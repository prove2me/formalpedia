-- Prove2me | Theorems.hex_51.hex_82.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_nash_decode
-- name    : NetworkEquilibriumCLS.LinearNash.Grid.grid_nash_decode
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:06.561022+00:00
-- url     : https://prove2.me/theorems/51822e07-b3e3-46ef-b20c-13693f966470
-- title:
--   Equilibria of the grid network decode to coordination equilibria
-- statement:
--   Let $G$ be a binary-action network coordination game with $N\ge1$ players and payoffs in $[0,1]$, and let $\mathcal N(G)$ be its grid congestion network. Let $a$ be any valid answer of the congestion problem on $\mathcal N(G)$: for every player a finite list of simple source–sink paths with nonnegative rational probabilities summing to one, forming an exact mixed Nash equilibrium against all simple-path deviations. Define
--   $$x_i=\Pr\nolimits_a[\text{player } i \text{ uses the canonical path } P_{2i+1}] .$$
--   Then $x\in[0,1]^N$ is an exact Nash equilibrium of $G$.
--
--   The proof shows that original players never put weight on noncanonical paths, and that on canonical profiles the cost of player $i$ equals $T+L+\deg_G(i)-u_i(a)$ (Eq. (11)), so the restricted game is strategically equivalent to $G$.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 5.1, pp.14-16; p.15-16, Eq. (11): 'Setting x_i to be the probability of choosing P_{2i} gives a Nash equilibrium x of G'

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet

open NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.Grid.grid_nash_decode :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N), CoordinationValid G →
      ∀ a : SparseAnswer (Grid.gridNet G), SparseAnswerValid (Grid.gridNet G) a →
        CoordinationNash G (fun i => (Grid.decodeX G a i : ℝ)) := by sorry
