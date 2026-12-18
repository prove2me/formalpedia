-- Prove2me | Theorems.hex_6c.hex_32.Thm_TuzaBelowEightThirds_TuzaEndToEnd_boundary_decomposition
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.boundary_decomposition
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:50.402978+00:00
-- url     : https://prove2.me/theorems/6c32cc98-3f54-5926-8f9a-dcb1564eb511
-- title:
--   Boundary decomposition: regional cover bound and exact two-coloring rules outside H
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, source set $Q = Q(O, P)$, touched paired-root count $u = |\mathrm{touchedPairedRoots}(O, A, Q)|$, and zero-free-page source set $Q_0^{\mathrm{free}} = \mathrm{zeroFreePageSources}(G, O, A, P)$. Then there exist an integer $\mu \in \mathbb{N}$, subsets $C_L \subseteq \mathrm{untouchedPairedRoots}(O, A, Q)$ and $C_R \subseteq E(G)$ with $|C_L| + |C_R| = \mu$, and an explicit list $\mathcal{R}_{\mathrm{ord}}$ of ordinary boundary two-coloring rules such that:
--
--   $$
--   \tau(G) + |A| + u + \mu \le 3|O|, \qquad 3|O| \le \bigl|\mathrm{firedEdges}(\mathrm{initRules},\, \mathbf{0})\bigr|,
--   $$
--
--   with exact scaled rule weights
--
--   $$
--   8 \sum_{r \in \mathrm{initRules}} \mathrm{ruleCount}(r) = 4\bigl(3|O| + 3|A| + |Q|\bigr) \cdot 2^{|V|}, \qquad 8 \sum_{r \in \mathrm{zeroFreePageGateRules}} \mathrm{ruleCount}(r) = 8|Q_0^{\mathrm{free}}| \cdot 2^{|V|},
--   $$
--
--   $$
--   8 \sum_{r \in \mathcal{R}_{\mathrm{ord}}} \mathrm{ruleCount}(r) = (4\mu + 4u) \cdot 2^{|V|},
--   $$
--
--   and for every triangle $T$ of $G$ outside $H = G - E(A)$ that is not a set-aside boundary triangle with $\mathrm{posOfBoundary}(O, A, T) \notin C_L$, the combined rule list `initRules ++ zeroFreePageGateRules ++ ordRules` fires at least one edge of $T$ under every vertex 2-coloring $c : V \to \mathrm{Bool}$. This packages Proposition A.2 as the master interface exporting all Appendix A bounds into the global coloring and switching assembly.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.boundary_decomposition [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    ∃ (mu : ℕ) (CL : Finset (Finset V)) (CR : Finset (Sym2 V))
      (ordRules : List (ColorRule V)),
      CL.card + CR.card = mu ∧
      CL ⊆ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P) ∧
      tau G + lt.A.card + (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card + mu ≤ 3 * lt.O.card ∧
      8 * ((initRules G lt.O lt.A (Q lt.O lt.P)).map ruleCount).sum =
        4 * (3 * lt.O.card + 3 * lt.A.card + (Q lt.O lt.P).card) * 2 ^ Fintype.card V ∧
      8 * ((zeroFreePageGateRules G lt.O lt.A lt.P).map ruleCount).sum =
        8 * (zeroFreePageSources G lt.O lt.A lt.P).card * 2 ^ Fintype.card V ∧
      8 * (ordRules.map ruleCount).sum =
        (4 * mu + 4 * (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card) * 2 ^ Fintype.card V ∧
      3 * lt.O.card ≤ (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P)) (fun _ => false)).card ∧
      (∀ T : Finset V, G.IsNClique 3 T →
        ¬ (G.deleteEdges (packEdges lt.A : Set (Sym2 V))).IsNClique 3 T →
        ¬ (IsSetAsideBoundary G lt.O lt.A lt.P T ∧ posOfBoundary lt.O lt.A T ∉ CL) →
        ∀ c : V → Bool,
          ¬ Disjoint (triEdges T)
            (firedEdges (initRules G lt.O lt.A (Q lt.O lt.P) ++
              zeroFreePageGateRules G lt.O lt.A lt.P ++ ordRules) c)) := by sorry
