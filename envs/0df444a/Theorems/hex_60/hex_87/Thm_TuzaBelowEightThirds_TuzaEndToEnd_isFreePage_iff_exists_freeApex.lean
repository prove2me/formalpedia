-- Prove2me | Theorems.hex_60.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isFreePage_iff_exists_freeApex
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.isFreePage_iff_exists_freeApex
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:36.913557+00:00
-- url     : https://prove2.me/theorems/60873729-d8ab-57c3-9453-32e609fcc187
-- title:
--   Equivalence between free pages of a source and vertices in its free-apex set
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $q, F \subseteq V$ be finite vertex sets. Write `IsFreePage lt q F` for the predicate that $q \in Q(O, P)$ and $F$ is a triangle in $H = G - E(A)$ containing the red base of $q$ whose other two edges are unoccupied blue edges in $E(O) \setminus E(A \cup P)$, write `freeApices lt q` for the set $X(q)$ of valid free-page apices of $q$, and write `freePageOf O q x` for $\{x\} \cup \mathrm{sourceBaseVerts}(O, q)$. Then
--
--   $$
--   \mathrm{IsFreePage}(\mathrm{lt}, q, F) \iff \exists\, x \in \mathrm{freeApices}(\mathrm{lt}, q),\quad F = \mathrm{freePageOf}(O, q, x).
--   $$
--
--   This equivalence translates set-level free-page membership into vertex-level apex membership throughout the single-source uniqueness and residual cover proofs of Appendix B.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.isFreePage_iff_exists_freeApex {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q F : Finset V} :
    IsFreePage lt q F ↔ ∃ x ∈ freeApices lt q, F = freePageOf lt.O q x := by sorry
