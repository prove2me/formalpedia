-- Prove2me | Theorems.hex_d7.hex_a6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_crossCoveredGates_fired_by_checkRules
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.crossCoveredGates_fired_by_checkRules
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:52:33.079597+00:00
-- url     : https://prove2.me/theorems/d7a609c4-c1af-5c86-a4de-0a5a1b8bc7f3
-- title:
--   Unconditional Crossing Firing of Cross-Covered Gates in Check Rules
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, and let $e \in \mathrm{crossCoveredGates}$ be any gate receiving an unconditional crossing rule in the check-triangle rule system (either gate of an unselected page in a greedy group of size $\delta > 4$, or the noncentral gate of a selected nonprivate page in a group of size $\delta \ge 4$). Then for every vertex two-coloring $c : V \to \{0, 1\}$ on which $e$ crosses,
--
--   $$
--   \mathrm{isCross}(c, e) = \mathrm{true} \implies e \in \mathrm{firedEdges}(\mathcal{R}_{\mathrm{check}}, c).
--   $$
--
--   This firing guarantee permits every set-aside boundary triangle using a gate in `crossCoveredGates` to be excluded from $S_{\mathrm{rem}}$ at zero additional boundary weight.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2, Proposition 3.5 (TuzaSection34.lean)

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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.crossCoveredGates_fired_by_checkRules [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {e : Sym2 V} (he : e ∈ crossCoveredGates lt) {c : V → Bool}
    (hcr : isCross c e = true) :
    e ∈ firedEdges (checkRules lt) c := by sorry
