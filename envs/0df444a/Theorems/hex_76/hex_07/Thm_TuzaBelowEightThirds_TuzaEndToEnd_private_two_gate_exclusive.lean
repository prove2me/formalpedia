-- Prove2me | Theorems.hex_76.hex_07.Thm_TuzaBelowEightThirds_TuzaEndToEnd_private_two_gate_exclusive
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.private_two_gate_exclusive
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:11.471558+00:00
-- url     : https://prove2.me/theorems/7607c812-f141-50bd-ad91-7f03fee13105
-- title:
--   Exclusivity between one-gate (private) and two-gate check-triangle contacts
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$. Suppose a source $q$ is the unique source of a one-gate check triangle $J_1$ ($\mathrm{checkSources}(\mathrm{lt}, J_1) = \{q\}$). Then $q$ cannot also be incident to any two-gate check triangle $J_2$:
--
--   $$
--   \neg\Bigl(\mathrm{IsCheckTri}(\mathrm{lt}, J_2) \;\wedge\; q \in \mathrm{checkSources}(\mathrm{lt}, J_2) \;\wedge\; |\mathrm{checkSources}(\mathrm{lt}, J_2)| = 2\Bigr).
--   $$
--
--   This establishes Proposition B.2(3), decoupling private-source wing contacts from nonsingleton two-gate contacts.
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

theorem TuzaBelowEightThirds.TuzaEndToEnd.private_two_gate_exclusive {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q J₁ J₂ : Finset V}
    (hJ1 : IsCheckTri lt J₁) (hcs1 : checkSources lt J₁ = {q})
    (hJ2 : IsCheckTri lt J₂) (hq2 : q ∈ checkSources lt J₂)
    (hcard2 : (checkSources lt J₂).card = 2) : False := by sorry
