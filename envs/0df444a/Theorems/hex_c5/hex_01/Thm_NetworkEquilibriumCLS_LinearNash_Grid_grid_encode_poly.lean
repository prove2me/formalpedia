-- Prove2me | Theorems.hex_c5.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_encode_poly
-- name    : NetworkEquilibriumCLS.LinearNash.Grid.grid_encode_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:35.146061+00:00
-- url     : https://prove2.me/theorems/c50168af-8349-4c69-aa46-5439622e0780
-- title:
--   The grid network is computable in polynomial time
-- statement:
--   There is a polynomial-time computable map $f$ on binary strings such that, for every binary-action network coordination game $G$ with $N\ge1$ players,
--   $$f(\mathrm{enc}(G))=\mathrm{enc}(\mathcal N(G)),$$
--   where $\mathcal N(G)$ is the grid congestion network of Section 5.
--
--   This is the instance map of the reduction from Network-Coordination-Nash to acyclic Network-Congestion-Nash; the network has polynomially many vertices, edges and players and its coefficients have polynomial encoding length.
--
--   **Formalization Note** $f$ is computed by one of Cook's one-tape machines in time $|w|^k+k$; the code of $G$ lists only edges $i<j$ of the coordination graph with their four payoffs, which is all the construction uses.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 5.1, pp.14-16; p.16: 'The constructed network has O(N^2) vertices and edges, and O(N^5) players. All coefficients have polynomial encoding length.'

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet

open NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.Grid.grid_encode_poly :
    ∃ f : List Bool → List Bool, PolyTime f ∧
      ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N), f (encCoordination G) = encNetwork (Grid.gridNet G) := by sorry
