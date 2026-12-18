-- Prove2me | Theorems.hex_5a.hex_1b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_exists_row_for_unpaired
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_exists_row_for_unpaired
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:11.724858+00:00
-- url     : https://prove2.me/theorems/5a1b811d-7a1e-5099-b132-02b697d196c0
-- title:
--   Independent Switch-Row Realization for Every Unpaired Root
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a finite simple graph $G = (V, E)$, let $e_I : \mathrm{Fin}\,|T| \simeq T$ enumerate the toggled set $T = Q_L^{\mathrm{priv}} \cup Q_L^{\mathrm{safe}}$, and let $R \in \mathrm{unpairedRoots}(O, A)$ be an unpaired root. For any Boolean switch assignment $w : \mathrm{Fin}\,|T| \to \{0, 1\}$, write $K_w = A \cup P_w$ for the switched combined packing and $E_{\mathrm{freeMov}}(w)$ for the set of free moving edges of $T$ under $w$. Then there exists a switch-row descriptor $\mathrm{row} : \mathrm{Row}(\mathrm{Fin}\,|T|)$ (having $n_{\mathrm{fix}} \ge 1$ fixed occupied edges and $n_{\mathrm{mov}} \le 2$ moving edges controlled by distinct coordinates) such that for every $w : \mathrm{Fin}\,|T| \to \{0, 1\}$,
--
--   $$
--   \mathrm{row}.\mathrm{occ}(w) = |E(R) \cap E(K_w)| \quad \land \quad \mathrm{row}.\mathrm{free}(w) = |E(R) \cap E_{\mathrm{freeMov}}(w)|.
--   $$
--
--   This embeds every unpaired root into the two-bit local expectation model whose occupancy $I = \mathrm{row}.\mathrm{occ}(w)$ and free-moving count $F = \mathrm{row}.\mathrm{free}(w)$ satisfy $\mathbb{E}[F] \le \Pr(I = 1) + 3\,\Pr(I = 3)$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 5, Lemma 5.1 (TuzaSection56.lean)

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
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_exists_row_for_unpaired {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (eI : Fin (Fintype.card { q // q ∈ sec56_T lt }) ≃ { q // q ∈ sec56_T lt })
    {R : Finset V} (hR : R ∈ unpairedRoots lt.O lt.A) :
    ∃ row : Tuza.Row (Fin (Fintype.card { q // q ∈ sec56_T lt })),
      ∀ w : Fin (Fintype.card { q // q ∈ sec56_T lt }) → Bool,
        row.occ w =
          ((triEdges R ∩ packEdges (sec56_switchedLex lt
            (sec56_flippedOf_subset_Q_L lt (w ∘ eI.symm))).K).card : ℤ) ∧
        row.free w =
          ((triEdges R ∩ sec56_freeMovingEdges lt (w ∘ eI.symm)).card : ℤ) := by sorry
