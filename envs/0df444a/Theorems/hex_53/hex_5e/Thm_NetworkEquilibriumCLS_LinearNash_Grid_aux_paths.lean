-- Prove2me | Theorems.hex_53.hex_5e.Thm_NetworkEquilibriumCLS_LinearNash_Grid_aux_paths
-- name    : NetworkEquilibriumCLS.LinearNash.Grid.aux_paths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:22.375493+00:00
-- url     : https://prove2.me/theorems/535e189d-be51-4acd-9337-24ca17848d9d
-- title:
--   Auxiliary players of the grid network have a unique path
-- statement:
--   In the grid congestion network $\mathcal N(G)$ of a coordination game with $N\ge1$ players, every auxiliary player has exactly one simple source–sink path: an auxiliary player attached to the horizontal edge from position $(\rho,j)$ to $(\rho,j+1)$ can only use that edge, and an auxiliary player attached to an unused slot has source equal to sink and only the empty path.
--
--   Consequently, every horizontal edge is always used by its $K$ auxiliary players, which makes its linear latency behave like a constant.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 5.1, pp.14-16; p.16: 'we add K := 16N^3 auxiliary players whose source and destination are the tail and head of that edge ... Each auxiliary player has a unique path'

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet

open NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.Grid.aux_paths :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (p : Fin (Grid.gridNet G).players), N ≤ p.val →
      ∀ es : List (Fin (Grid.gridNet G).edges), IsPath (Grid.gridNet G) p es →
        es.map Fin.val =
          (if (p.val - N) / Grid.Kc N % Grid.L N + 1 ≤ (p.val - N) / Grid.Kc N / Grid.L N then
            [Grid.slot N 1 ((p.val - N) / Grid.Kc N / Grid.L N) ((p.val - N) / Grid.Kc N % Grid.L N)]
          else []) := by sorry
