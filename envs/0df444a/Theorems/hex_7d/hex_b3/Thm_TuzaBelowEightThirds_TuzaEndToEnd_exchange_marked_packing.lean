-- Prove2me | Theorems.hex_7d.hex_b3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exchange_marked_packing
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.exchange_marked_packing
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:00.671849+00:00
-- url     : https://prove2.me/theorems/7db3970d-4901-546f-9032-c909917fd0d1
-- title:
--   General Augmenting Exchange and Mark-Loss Accounting for Marked Packings
-- statement:
--   Let $(\mathcal{N}, \mathcal{M}, \mathcal{U})$ be a marked packing in $G_0$, let $X \subseteq \mathcal{N}$ be a subset of packing triangles, and let $\mathcal{I}$ be a triangle packing in $G_0$ with $|\mathcal{I}| = |X| + 1$ and $E(\mathcal{I}) \cap E(\mathcal{N} \setminus X) = \varnothing$. Suppose the free edges newly occupied by $\mathcal{I}$ satisfy $E(\mathcal{I}) \setminus E(\mathcal{N}) \subseteq F_{\mathrm{owned}} \cup F_{\mathrm{other}}$, where every edge $e \in F_{\mathrm{owned}}$ belongs to at least one triangle mark in $\mathcal{M}_X$ or tetrahedral mark in $\mathcal{U}_X$ owned by $X$. Then there exists a valid marked packing $(\mathcal{N}', \mathcal{M}', \mathcal{U}')$ in $G_0$ such that
--
--   $$
--   |\mathcal{N}'| = |\mathcal{N}| + 1 \quad \text{and} \quad |\mathcal{M}| + |\mathcal{U}| \le |\mathcal{M}'| + |\mathcal{U}'| + |\mathcal{M}_X| + |\mathcal{U}_X| + |F_{\mathrm{owned}}| + 2|F_{\mathrm{other}}|.
--   $$
--
--   This master exchange lemma provides the unified validity verification and double-counting loss bound used in both Step 1 and Step 2 of the marked packing lemma.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C, Lemma C.2 (TuzaAppendixC.lean)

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem TuzaBelowEightThirds.TuzaEndToEnd.exchange_marked_packing (mp : MarkedPacking G₀)
    {X I : Finset (Finset V)} {F_owned F_other : Finset (Sym2 V)}
    (hXN : X ⊆ mp.N)
    (hI_pack : IsTrianglePacking G₀ I)
    (hI_card : I.card = X.card + 1)
    (hI_disj : Disjoint (packEdges I) (packEdges (mp.N \ X)))
    (hF_cover : packEdges I \ packEdges mp.N ⊆ F_owned ∪ F_other)
    (hF_owned : ∀ e ∈ F_owned,
      e ∈ packEdges (triMarksOwnedBy mp X) ∨ e ∈ tetPackEdges (tetMarksOwnedBy mp X)) :
    ∃ mp' : MarkedPacking G₀,
      mp'.N.card = mp.N.card + 1 ∧
      mp.M.card + mp.U.card ≤
        mp'.M.card + mp'.U.card +
          (triMarksOwnedBy mp X).card + (tetMarksOwnedBy mp X).card +
          F_owned.card + 2 * F_other.card := by sorry
