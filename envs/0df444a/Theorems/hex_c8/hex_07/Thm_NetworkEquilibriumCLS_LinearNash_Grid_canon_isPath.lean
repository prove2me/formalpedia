-- Prove2me | Theorems.hex_c8.hex_07.Thm_NetworkEquilibriumCLS_LinearNash_Grid_canon_isPath
-- name    : NetworkEquilibriumCLS.LinearNash.Grid.canon_isPath
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:34.905798+00:00
-- url     : https://prove2.me/theorems/c80788df-f6dd-4c7d-8f35-91bc88881fd5
-- title:
--   Canonical paths of the grid network are simple source-sink paths
-- statement:
--   In the grid congestion network $\mathcal N(G)$ of a coordination game with $N\ge1$ players, for every player $i$ and each action $b\in\{0,1\}$, the canonical path $P_{2i+b}$ — the source edge into row $r=2i+b$, row $r$ up to the diagonal with the congestion edge at every shared position, then column $r$ down to the destination edge — is a simple directed path from the source $s_i$ to the sink $t_i$ of player $i$.
--
--   The two canonical paths are the strategies corresponding to the two actions of player $i$.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 5.1, pp.14-16; p.15: 'let P_r be the path that enters row r, follows it to (r,r), and then follows column r to the destination'

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet

open NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.Grid.canon_isPath :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (i : Fin N) (b : ℕ), b < 2 →
      IsPath (Grid.gridNet G) (Grid.origPlayer G i) (Grid.canonPath G (2 * i.val + b)) := by sorry
