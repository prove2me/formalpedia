-- Prove2me | Theorems.hex_60.hex_7d.Thm_TuzaBelowEightThirds_TuzaEndToEnd_erdos_167_upstream_bootstrapped
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_bootstrapped
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:48.742491+00:00
-- url     : https://prove2.me/theorems/607da1f9-0a23-57b2-8ff1-28e16b5098b5
-- title:
--   Erdős Problem #167 Bootstrapped Upstream-Predicate Bound ($\lfloor 3062375k/1149087 \rfloor$)
-- statement:
--   Let $G$ be any simple undirected graph on a finite vertex type $V$ with decidable equality (with no `[DecidableRel G.Adj]` assumption), and let $k \in \mathbb{N}$. If every vertex-intersection triangle packing $P$ (`UpstreamTrianglePacking G P`) has cardinality at most $k$, then $G$ can be made triangle-free by deleting at most $\lfloor 3062375k / 1149087 \rfloor$ edges of $G$:
--
--   $$\bigl(\forall P,\ \mathrm{UpstreamTrianglePacking}(G, P) \implies |P| \le k\bigr) \implies \mathrm{UpstreamCanBeMadeTriangleFree}\!\left(G, \left\lfloor \frac{3062375\,k}{1149087} \right\rfloor\right).$$
--
--   This theorem expresses the sharpened Corollary 1.2 ratio directly in the upstream `FormalConjectures` specification of Erdős Problem #167.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_bootstrapped {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ)
    (hpack : ∀ P : Finset (Finset V), UpstreamTrianglePacking G P → P.card ≤ k) :
    UpstreamCanBeMadeTriangleFree G (3062375 * k / 1149087) := by sorry
