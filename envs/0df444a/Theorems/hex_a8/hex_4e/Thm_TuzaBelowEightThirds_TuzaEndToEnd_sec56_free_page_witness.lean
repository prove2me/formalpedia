-- Prove2me | Theorems.hex_a8.hex_4e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_free_page_witness
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_free_page_witness
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:57:48.622258+00:00
-- url     : https://prove2.me/theorems/a84e8213-4ee4-5f13-8620-6df3a69c2a01
-- title:
--   Free-Page Packing Witness, Second-Marking Upper Bounds, and J0 Cover Inequality
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$ with parameters $k = |O|$, $\tau = \tau(G)$, $a = |A|$, $p = |Q|$, $m = |P|$, $u = |\mathrm{touchedPairedRoots}(O, A, Q)|$, $j = |H_L|$, $\eta = k - a - m$, $d = 3k - \tau$, $t = d - a$, and $B = k + d + 6\eta - 2a - p - j$. Let $R_{\mathrm{rep}}$ be any subset of sources, and let $J_0 = \mathrm{reducedFreePageGraph}(O, A, P)$. Then there exists a triangle packing $\mathcal{F}$ in $G$ consisting entirely of free pages of sources in $Q$ such that
--
--   $$
--   |\mathcal{F}| = |Q_L| + \nu(J_0), \qquad |\mathcal{F}| \le d + 9\eta - a + u + 2(m - p) + t, \qquad |\mathcal{F}| \le u + 2j + 2B - 5\eta,
--   $$
--
--   together with the cover inequality $\tau + p \le 3(a + m) + 2|Q_L| + \tau(J_0)$. This combines Lemmas 6.1 and 6.2 into a single witness theorem ready for both baseline ($8/3$) and bootstrapped ($4949/1857$) elimination.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 6, Lemmas 6.1 and 6.2 (TuzaSection56.lean)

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
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_free_page_witness [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (R_rep : Finset (Finset V)) :
    let c : Tuza.Counts := {
      k := lt.O.card
      tau := tau G
      a := lt.A.card
      p := lt.Q.card
      m := lt.P.card
      u := (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card
      v := (R_rep ∩ links lt.O lt.A (Q lt.O lt.P)).card
      j := (H_L lt).card
    }
    ∃ F : Finset (Finset V),
      IsTrianglePacking G F ∧
      (∀ T ∈ F, ∃ q ∈ lt.Q, IsFreePage lt q T) ∧
      F.card = (Q_L lt).card + nu (reducedFreePageGraph lt) ∧
      (F.card : ℤ) ≤ c.d + 9 * c.eta - c.a + c.u + 2 * (c.m - c.p) + c.t ∧
      (F.card : ℤ) ≤ c.u + 2 * c.j + 2 * c.B - 5 * c.eta ∧
      tau G + lt.Q.card ≤
        3 * (lt.A.card + lt.P.card) + 2 * (Q_L lt).card + tau (reducedFreePageGraph lt) := by sorry
