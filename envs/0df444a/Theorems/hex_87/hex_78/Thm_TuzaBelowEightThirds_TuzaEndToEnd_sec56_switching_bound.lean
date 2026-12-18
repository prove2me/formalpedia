-- Prove2me | Theorems.hex_87.hex_78.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_switching_bound
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_switching_bound
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:57:50.289481+00:00
-- url     : https://prove2.me/theorems/87785830-4b9b-5e59-9000-82363ceb8743
-- title:
--   Simultaneous Switching Bound and Nonnegativity of B
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$ with census parameters $k = |O|$, $\tau = \tau(G)$, $a = |A|$, $p = |Q|$, $m = |P|$, and $u = |\mathrm{touchedPairedRoots}(O, A, Q)|$. Let $R_{\mathrm{rep}} \subseteq Q_L^{\mathrm{priv}}$ be a hinge-injective representative subset of size $j = |H_L|$, and set $v = |R_{\mathrm{rep}} \cap \mathrm{links}|$, $b = |Q_L^{\mathrm{priv}}|$, $\lambda_{\mathrm{safe}} = |Q_L^{\mathrm{safe}}|$, and $v_T^{\mathrm{ex}} = |((Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}) \setminus R_{\mathrm{rep}}) \cap \mathrm{links}|$. Define the auxiliary quantities $\eta = k - a - m$, $d = 3k - \tau$, $t = d - a$, $V = t - u + v$, and $B = k + d + 6\eta - 2a - p - j$. Then
--
--   $$
--   0 \le B \quad \text{and} \quad 2(b + \lambda_{\mathrm{safe}}) \le V + v_T^{\mathrm{ex}} + j + 5B - 5\eta.
--   $$
--
--   Here $0 \le B$ closes the noncircular $8/3$ baseline theorem, while the switching inequality supplies the key Section 5 constraint feeding into the exact $11$-slack dual elimination.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Sections 4 and 5, Lemma 5.1 (TuzaSection56.lean)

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
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_switching_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (R_rep : Finset (Finset V))
    (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (hRep_card : R_rep.card = (H_L lt).card)
    (hRep_hinge_inj : ∀ q₁ ∈ R_rep, ∀ q₂ ∈ R_rep,
      hingeEdgeSet lt q₁ = hingeEdgeSet lt q₂ → q₁ = q₂) :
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
    let v_T_ex : ℤ :=
      (((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep) ∩ links lt.O lt.A (Q lt.O lt.P)).card
    0 ≤ c.B ∧
    2 * ((Q_L_priv lt).card + (Q_L_safe lt).card : ℤ) ≤
      c.V + v_T_ex + c.j + 5 * c.B - 5 * c.eta := by sorry
