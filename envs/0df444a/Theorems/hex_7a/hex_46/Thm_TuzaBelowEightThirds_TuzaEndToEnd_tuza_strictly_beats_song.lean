-- Prove2me | Theorems.hex_7a.hex_46.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_strictly_beats_song
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.tuza_strictly_beats_song
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:53.348619+00:00
-- url     : https://prove2.me/theorems/7a46f39c-0dae-5473-8247-958168f3fd81
-- title:
--   Strict Dominance of Theorem 1.1 over Song's Universal Cluster Bound
-- statement:
--   Let $G$ be any finite simple undirected graph on a finite vertex type $V$ (with decidable equality and adjacency). Then Song's universal cluster inequality holds globally and becomes strict whenever $G$ contains at least one triangle:
--
--   $$27\,\tau(G) + c_\Delta(G) \le 72\,\nu(G) \qquad \text{and} \qquad \bigl(1 \le \nu(G) \implies 27\,\tau(G) + c_\Delta(G) < 72\,\nu(G)\bigr).$$
--
--   This result certifies that Theorem 1.1 strictly improves Song's cluster bound on both coefficients ($4949/1857 < 72/27$ and $70/1857 > 1/27$) for every graph containing a triangle.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 1 / TuzaMain.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.tuza_strictly_beats_song (G : SimpleGraph V) [DecidableRel G.Adj] :
    27 * tau G + cDelta G ≤ 72 * nu G ∧
    (1 ≤ nu G → 27 * tau G + cDelta G < 72 * nu G) := by sorry
