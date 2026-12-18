-- Prove2me | Theorems.hex_4b.hex_52.Thm_TuzaBelowEightThirds_TuzaEndToEnd_gate_partners_weight
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.gate_partners_weight
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:28.541708+00:00
-- url     : https://prove2.me/theorems/4b521402-780a-5b0e-9b72-99e7938c07f5
-- title:
--   Scaled Weight Bound for a Gate Crossing Simultaneously with at Least One Partner
-- statement:
--   Let $V$ be a finite vertex type with decidable equality, let $w, u \in V$ be distinct vertices ($w \neq u$), and let $S \subseteq V$ be a finset of partner heads avoiding both $w$ and $u$ ($w \notin S$, $u \notin S$). Under uniform vertex two-colorings $c : V \to \mathrm{Bool}$, the number of colorings for which the gate $wu$ crosses and at least one partner gate $wv$ ($v \in S$) also crosses satisfies
--
--   $$8 \cdot \bigl|\{c : V \to \mathrm{Bool} \mid c(w) \neq c(u) \wedge \exists v \in S,\ c(w) \neq c(v)\}\bigr| \le w(|S|) \cdot 2^{|V|},$$
--
--   where $w(0) = 0$, $w(1) = 2$, $w(2) = 3$, and $w(d) = 4$ for $d \ge 3$.
--
--   This theorem realizes the conditional gate-rule weight function of Section 3.2 directly on `SimpleGraph V`, certifying the exact scaled costs $0, 2, 3, 4$ for two-gate check-triangle contacts sharing a common tail $w$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2 (Proposition 3.5) / TuzaCore.lean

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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem TuzaBelowEightThirds.TuzaEndToEnd.gate_partners_weight {V : Type*} [Fintype V] [DecidableEq V]
    {w u : V} {S : Finset V} (hwS : w ∉ S) (huS : u ∉ S) (hwu : w ≠ u) :
    8 * (Finset.univ.filter (fun c : V → Bool =>
      c w ≠ c u ∧ ∃ v ∈ S, c w ≠ c v)).card ≤
      (if S.card = 0 then 0 else if S.card = 1 then 2 else if S.card = 2 then 3 else 4) *
        2 ^ Fintype.card V := by sorry
