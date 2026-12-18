-- Prove2me | Theorems.hex_9f.hex_f6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_marked_bound_w
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_marked_bound_w
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:10.311875+00:00
-- url     : https://prove2.me/theorems/9ff6a26d-b01c-53fb-be88-ce50718cfb20
-- title:
--   Marked Packing Bound Across Every Simultaneous Switch State
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, let $R_{\mathrm{rep}} \subseteq Q_L^{\mathrm{priv}}$ be a hinge-injective representative subset of size $|H_L|$, and let $w : T \to \{0, 1\}$ be any switch assignment on $T = Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}$, yielding the switched packing $K_w = A \cup P_w$. Let $M_w = \{R \in O : |E(R) \cap E(K_w)| = 1\}$ be the set of singly occupied roots under $w$. Then
--
--   $$
--   \tau(G) + 9(|A| + |P|) + |M_w| + |H_L| \le 12|O|.
--   $$
--
--   Equivalently, the full-root excess satisfies $0 \le c_3(w) \le B$ uniformly over all $2^{|T|}$ switch states, proving equation (4.2) of Section 4 and supplying the marked-packing input to the switch-cube census in Section 5.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 4, Equation (4.2) (TuzaSection56.lean)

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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_marked_bound_w {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {R_rep : Finset (Finset V)}
    (hRep_sub : R_rep ⊆ Q_L_priv lt)
    (hRep_card : R_rep.card = (H_L lt).card)
    (hRep_hinge_inj : ∀ q₁ ∈ R_rep, ∀ q₂ ∈ R_rep,
      hingeEdgeSet lt q₁ = hingeEdgeSet lt q₂ → q₁ = q₂)
    (w : { q // q ∈ sec56_T lt } → Bool) :
    let lt_w := sec56_switchedLex lt (sec56_flippedOf_subset_Q_L lt w)
    let M_w := lt.O.filter (fun R => (triEdges R ∩ packEdges lt_w.K).card = 1)
    tau G + 9 * (lt.A.card + lt.P.card) + M_w.card + (H_L lt).card ≤ 12 * lt.O.card := by sorry
