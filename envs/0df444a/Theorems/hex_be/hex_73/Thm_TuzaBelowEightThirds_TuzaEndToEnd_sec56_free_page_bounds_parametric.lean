-- Prove2me | Theorems.hex_be.hex_73.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_free_page_bounds_parametric
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_free_page_bounds_parametric
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:19.189138+00:00
-- url     : https://prove2.me/theorems/be73138e-785c-5085-99c9-5cc3cfb2830d
-- title:
--   Parametric Free-Page Cover and Packing Bounds for Bootstrapping
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$ with parameters $k = |O|$, $\tau = \tau(G)$, $a = |A|$, $p = |Q|$, $m = |P|$, $u = |\mathrm{touchedPairedRoots}(O, A, Q)|$, $j = |H_L|$, $\eta = k - a - m$, $d = 3k - \tau$, $t = d - a$, and $B = k + d + 6\eta - 2a - p - j$. Let $R_{\mathrm{rep}}$ be any subset of sources, and suppose that for natural numbers $a_0, b_0 \in \mathbb{N}$ the reduced free-page subgraph $J_0 = \mathrm{reducedFreePageGraph}(O, A, P)$ satisfies $a_0\,\tau(J_0) \le b_0\,\nu(J_0)$. Then there exists an integer $f = |Q_L| + \nu(J_0)$ satisfying
--
--   $$
--   f \le d + 9\eta - a + u + 2(m - p) + t, \qquad f \le u + 2j + 2B - 5\eta,
--   $$
--
--   and the parametric free-page cover inequality
--
--   $$
--   a_0\,(\tau + p) \le 3a_0\,(a + m) + 2a_0\,|Q_L| + b_0\,(f - |Q_L|).
--   $$
--
--   This parametric form enables both the primary elimination with $(a_0, b_0) = (3, 8)$ and the one-step bootstrapped sharpening with $(a_0, b_0) = (1857, 4949)$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 6, Lemmas 6.1-6.2, and Section 7 (TuzaSection56.lean)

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

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_free_page_bounds_parametric [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (R_rep : Finset (Finset V))
    {a0 b0 : ℕ}
    (hJ0 : a0 * tau (reducedFreePageGraph lt) ≤ b0 * nu (reducedFreePageGraph lt)) :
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
    ∃ f : ℤ,
      f = ((Q_L lt).card : ℤ) + (nu (reducedFreePageGraph lt) : ℤ) ∧
      f ≤ c.d + 9 * c.eta - c.a + c.u + 2 * (c.m - c.p) + c.t ∧
      f ≤ c.u + 2 * c.j + 2 * c.B - 5 * c.eta ∧
      (a0 : ℤ) * (c.tau + c.p) ≤
        (3 * (a0 : ℤ)) * (c.a + c.m) + (2 * (a0 : ℤ)) * ((Q_L lt).card : ℤ) +
          (b0 : ℤ) * (f - ((Q_L lt).card : ℤ)) := by sorry
