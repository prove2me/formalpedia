-- Prove2me | Theorems.hex_a3.hex_19.Thm_TuzaBelowEightThirds_TuzaEndToEnd_erdos_167_upstream_set_bootstrapped
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_set_bootstrapped
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:53.409835+00:00
-- url     : https://prove2.me/theorems/a319cce6-3485-5c65-9ee9-afb42f067b34
-- title:
--   Zero-Extra-Typeclass Erdős Problem #167 Bootstrapped Bound
-- statement:
--   Let $G$ be any simple undirected graph on a finite vertex type $V$ requiring only `[Fintype V]` (with neither `[DecidableEq V]` nor `[DecidableRel G.Adj]` assumed), and let $k \in \mathbb{N}$. If every family $P$ of $3$-cliques in $G$ whose distinct members have subsingleton vertex intersection (`UpstreamTrianglePackingSet G P`) has cardinality at most $k$, then $G$ can be made triangle-free by deleting at most $\lfloor 3062375k / 1149087 \rfloor$ edges of $G$:
--
--   $$\bigl(\forall P,\ \mathrm{UpstreamTrianglePackingSet}(G, P) \implies |P| \le k\bigr) \implies \mathrm{UpstreamCanBeMadeTriangleFree}\!\left(G, \left\lfloor \frac{3062375\,k}{1149087} \right\rfloor\right).$$
--
--   This theorem provides the most typeclass-minimal public formulation of Corollary 1.2, matching the pure mathematical statement of Erdős Problem #167 with zero auxiliary decidability assumptions.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_set_bootstrapped {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    (hpack : ∀ P : Finset (Finset V), UpstreamTrianglePackingSet G P → P.card ≤ k) :
    UpstreamCanBeMadeTriangleFree G (3062375 * k / 1149087) := by sorry
