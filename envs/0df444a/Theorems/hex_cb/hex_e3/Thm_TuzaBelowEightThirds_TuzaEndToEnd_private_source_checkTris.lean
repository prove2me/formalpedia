-- Prove2me | Theorems.hex_cb.hex_e3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_source_checkTris
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.private_source_checkTris
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:03.918511+00:00
-- url     : https://prove2.me/theorems/cbe3078d-05d0-5516-b6fb-8196a9a4393b
-- title:
--   Complete classification of check triangles incident to a private source
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $q = \{a, b, z\}$ be a private source (`IsPrivateSource lt q`) with pairwise distinct vertices $a, b, z$, red base $ab$, blue gates $az$ and $bz$, and unique free apex $x$ ($X(q) = \{x\}$). Then for every finite vertex set $J \subseteq V$,
--
--   $$
--   \bigl(\mathrm{IsCheckTri}(\mathrm{lt}, J) \;\wedge\; q \in \mathrm{checkSources}(\mathrm{lt}, J)\bigr) \iff \bigl(J = \{a, z, x\} \;\vee\; J = \{b, z, x\}\bigr).
--   $$
--
--   This proves the final assertion of Proposition B.2(3), identifying the exact two wing check triangles of every private source.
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
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.private_source_checkTris {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q : Finset V} {a b z x : V}
    (hpriv : IsPrivateSource lt q)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hq_eq : q = {a, b, z}) (hbase : sourceBaseSet lt.O q = {s(a, b)})
    (hgates : sourceGates lt.O q = {s(a, z), s(b, z)})
    (hverts : sourceBaseVerts lt.O q = {a, b})
    (hfree : freeApices lt q = {x}) (J : Finset V) :
    (IsCheckTri lt J ∧ q ∈ checkSources lt J) ↔ (J = {a, z, x} ∨ J = {b, z, x}) := by sorry
