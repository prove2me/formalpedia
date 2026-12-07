-- Prove2me | Theorems.hex_98.hex_a6.Thm_TuzaStrongInduction_thm07_unruined_book_exact_counts
-- name    : TuzaStrongInduction.thm07_unruined_book_exact_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:14:48.170003+00:00
-- url     : https://prove2.me/theorems/98a66826-c978-5ad4-9142-92a1435a5d9b
-- title:
--   Unruined 4-Vertex Active Book Exact Deletion Counts ($3/8 + 3/8 = 3/4$)
-- statement:
--   Consider an unruined 4-vertex active book with spine vertex $v$ and two opposite-edge endpoints $x, y$ colored independently and uniformly in $\{\mathrm{false}, \mathrm{true}\}$ (eight equally likely states).
--
--   Let `countBool3 unruinedSpineAdded` count the states in which the spine edge is added to the random transversal, and let `countBool3 unruinedOppAdded` count the states in which an opposite edge is added. Then
--
--   $$\mathrm{countBool3}(\mathrm{unruinedSpineAdded}) = 3, \quad \mathrm{countBool3}(\mathrm{unruinedOppAdded}) = 3, \quad 3 + 3 = 6.$$
--
--   Equivalently, the expected number of extra edges contributed by an unruined active book is $3/8 + 3/8 = 3/4$, establishing the baseline expectation term in the probabilistic transversal $(I_{2,\mathrm{big}}^{**})$.
--
--   **Formalization Note** Pure finite-domain exhaustive check over `Bool × Bool × Bool` from `ARR-2026-44H4743DA58AGA2Q` (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L149-L153

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm07_unruined_book_exact_counts :
    countBool3 unruinedSpineAdded = 3 ∧
    countBool3 unruinedOppAdded = 3 ∧
    countBool3 unruinedSpineAdded + countBool3 unruinedOppAdded = 6 := by sorry
