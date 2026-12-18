-- Prove2me | Theorems.hex_7c.hex_dc.Thm_TuzaBelowEightThirds_TuzaEndToEnd_erdos_167_upstream_4949
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_4949
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:52:26.908859+00:00
-- url     : https://prove2.me/theorems/7cdc3033-f035-5470-b51b-e113f2fda7c8
-- title:
--   Erdős Problem #167 Upstream-Predicate Bound ($\lfloor 4949k/1857 \rfloor$)
-- statement:
--   Let $G$ be any simple undirected graph on a finite vertex type $V$ with decidable equality (with no `[DecidableRel G.Adj]` assumption), and let $k \in \mathbb{N}$. If every family $P$ of $3$-cliques in $G$ intersecting pairwise in at most one vertex (`UpstreamTrianglePacking G P`) has cardinality at most $k$, then $G$ can be rendered triangle-free by deleting at most $\lfloor 4949k / 1857 \rfloor$ edges of $G$:
--
--   $$\bigl(\forall P,\ \mathrm{UpstreamTrianglePacking}(G, P) \implies |P| \le k\bigr) \implies \mathrm{UpstreamCanBeMadeTriangleFree}\!\left(G, \left\lfloor \frac{4949\,k}{1857} \right\rfloor\right).$$
--
--   This theorem packages Theorem 1.1 directly in the exact predicate signature of the upstream `FormalConjectures` specification of Erdős Problem #167.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 8 / TuzaMain.lean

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
import Definitions.hex_96.hex_3d.Def_TuzaBelowEightThirds_TuzaMain

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd

theorem TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_4949 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ)
    (hpack : ∀ P : Finset (Finset V), UpstreamTrianglePacking G P → P.card ≤ k) :
    UpstreamCanBeMadeTriangleFree G (4949 * k / 1857) := by sorry
