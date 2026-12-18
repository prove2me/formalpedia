-- Prove2me | Theorems.hex_be.hex_81.Thm_TuzaBelowEightThirds_TuzaEndToEnd_card_Q_L_eq_singletonGroups
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.card_Q_L_eq_singletonGroups
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:52:23.096984+00:00
-- url     : https://prove2.me/theorems/be8170b1-0308-580f-a64f-68a81afc6926
-- title:
--   Number of singleton-group sources equals the number of singleton groups
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, let $\mathrm{singletonGroups}(\mathrm{lt})$ be the list of greedy page groups of size $1$, and let $Q_L(\mathrm{lt}) = \mathrm{groupUnion}(\mathrm{singletonGroups}(\mathrm{lt}))$ be the finset of single sources placed in singleton groups. Then
--
--   $$
--   |Q_L(\mathrm{lt})| = |\mathrm{singletonGroups}(\mathrm{lt})|.
--   $$
--
--   This identifies the parameter $\lambda = |Q_L| = |L|$ with the singleton-group count appearing in the decomposition of $y = |Y|$.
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
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.card_Q_L_eq_singletonGroups {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : (Q_L lt).card = (singletonGroups lt).length := by sorry
