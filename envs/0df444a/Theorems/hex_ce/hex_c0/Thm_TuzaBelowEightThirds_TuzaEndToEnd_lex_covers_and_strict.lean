-- Prove2me | Theorems.hex_ce.hex_c0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_lex_covers_and_strict
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.lex_covers_and_strict
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:43.274746+00:00
-- url     : https://prove2.me/theorems/cec0592b-1bd9-5753-915f-38c4ad06243d
-- title:
--   Unified Coloring Cover Certificate and Strict All-Zero Coloring Slack
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$ with sizes $k = |O|$, $a = |A|$, $p = |Q|$, $m = |P|$, and triangle covering number $\tau = \tau(G)$, and let $R_{\mathrm{rep}} \subseteq Q_L^{\mathrm{priv}}$ be a representative private-source subset of size $j = |H_L|$ with pairwise distinct hinges. Denote by $s$ and $h$ the numbers of single and repeated sources in $Q$, by $y$ the number of greedy page groups (split into $\lambda = |Q_L|$ singleton groups, $M_{24}$ groups of size $2$ or $\ge 4$, and $M_3$ groups of size $3$), by $b = |Q_L^{\mathrm{priv}}|$, $\lambda_{\mathrm{safe}} = |Q_L^{\mathrm{safe}}|$, and $\lambda_{\mathrm{root}} = |Q_L^{\mathrm{root}}|$ the partition sizes of $Q_L$, and by $v_T^{\mathrm{ex}} = |((Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}) \setminus R_{\mathrm{rep}}) \cap \mathrm{links}|$ the count of extra toggled links. Then for the canonical census $c = \mathrm{lexCounts}(O, A, P, R_{\mathrm{rep}})$, there exists a valid covering certificate $z \in \mathrm{Covers}(c)$ matching all these exact graph counts (with boundary weight $W_\partial = z.\mathrm{boundary}$ and contact weight $W_T = z.\mathrm{contacts}$) such that whenever $k \ge 1$ and $3\tau \le 8k$, the strict coloring inequality holds:
--
--   $$
--   8\tau < 4(3k + 3a + p) + 8(p - s - h) + W_\partial + W_T.
--   $$
--
--   This capstone theorem of Sections 3-4 bridges all graph-level boundary, page-cover, and two-coloring constructions into the algebraic elimination interface used in Sections 4 and 7.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2, Proposition 3.5, and Section 7 (TuzaSection34.lean)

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
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem TuzaBelowEightThirds.TuzaEndToEnd.lex_covers_and_strict {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) (R_rep : Finset (Finset V))
    (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (hRep_card : R_rep.card = (H_L lt).card)
    (hRep_hinge_inj : ∀ q₁ ∈ R_rep, ∀ q₂ ∈ R_rep, hingeEdgeSet lt q₁ = hingeEdgeSet lt q₂ → q₁ = q₂) :
    ∃ z : (lexCounts lt R_rep).Covers,
      z.s = (singleSources lt).card ∧
      z.h = (repeatedSources lt).card ∧
      z.y = (groupCenters lt).card ∧
      z.L = (Q_L lt).card ∧
      z.M24 = (size24Groups lt).length ∧
      z.M3 = (size3Groups lt).length ∧
      z.b = (Q_L_priv lt).card ∧
      z.lam_safe = (Q_L_safe lt).card ∧
      z.lam_root = (Q_L_root lt).card ∧
      z.v_T_ex = (((Q_L_priv lt ∪ Q_L_safe lt) \ R_rep) ∩ links lt.O lt.A (Q lt.O lt.P)).card ∧
      (1 ≤ lt.O.card → 3 * tau G ≤ 8 * lt.O.card → (lexCounts lt R_rep).Strict z) := by sorry
