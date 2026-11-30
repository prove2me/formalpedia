-- Prove2me | Theorems.hex_94.hex_77.Thm_NetworkEquilibriumCLS_LinearNash_Grid_grid_decode_poly
-- name    : NetworkEquilibriumCLS.LinearNash.Grid.grid_decode_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:27:55.708+00:00
-- url     : https://prove2.me/theorems/947758c4-3b30-4d89-96d8-64ba70502a7d
-- title:
--   The equilibrium decoder of the grid reduction is polynomial-time
-- statement:
--   There is a polynomial-time computable map $g$ on tagged pairs such that, for every binary-action network coordination game $G$ with $N\ge1$ players and every sparse answer $a$ (lists of edge-index paths with rational probabilities, one list per player) of the grid congestion network $\mathcal N(G)$,
--   $$g\big(\mathrm{enc}(G)\,\#\,\mathrm{enc}(a)\big)=\mathrm{enc}(x),\qquad x_i=\sum_{(P,p)\in a_i:\ P=P_{2i+1}}p,$$
--   i.e. $g$ outputs the rational vector of probabilities that each original player assigns to its canonical path of label $2i+1$ (paths compared as edge sets).
--
--   This is the answer map of the reduction; combined with the equilibrium correspondence it decodes every exact equilibrium.
--
--   **Formalization Note** The pair is the published tagged-pair code over `Option (Bool ⊕ Bool)`; $g$ runs on Cook's one-tape machines in polynomial time on all inputs.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), proof of Theorem 5.1, pp.14-16; p.16: decoder x_i := probability of the canonical path

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet

open NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.Grid.grid_decode_poly :
    ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, PolyTime g ∧
      ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (a : SparseAnswer (Grid.gridNet G)),
        g (pairCode (encCoordination G) (encSparseAnswer (Grid.gridNet G) a)) =
          encVector (Grid.decodeX G a) := by sorry
