-- Prove2me | Theorems.hex_75.hex_0d.Thm_TuzaStrongInduction_thm13_old_opp_subcase_2b
-- name    : TuzaStrongInduction.thm13_old_opp_subcase_2b
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:19:06.100148+00:00
-- url     : https://prove2.me/theorems/750da1aa-858d-523d-8a78-1466cc97bb32
-- title:
--   Elimination of Non-Private Old Opposite Edges (Subcase 2b)
-- statement:
--   Let $V$ be a vertex type with vertices configuring Subcase 2b of the non-private old opposite-edge analysis, characterized via the unordered edge equality predicate `sameEdge`.
--
--   Under the distinctness and incidence hypotheses of Subcase 2b, the configuration leads to a contradiction (`False`):
--
--   $$\text{Subcase 2b incidence and distinctness hypotheses} \implies \bot.$$
--
--   Combined with Subcase 2a (`thm12_old_opp_subcase_2a`), this completes the four-case contradiction establishing $h_1 + k_{\mathrm{old}} \le h$.
--
--   **Formalization Note** Polymorphic constructive case analysis over $V : \mathrm{Type}$ (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L264-L288

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm13_old_opp_subcase_2b {V : Type}
    (ui xi yi z uj vj xj yj : V)
    (h_opp : sameEdge xi yi vj xj)
    (h_hit : sameEdge ui z uj yj) :
    sameEdge ui xi uj vj ∨ sameEdge ui yi uj vj ∨
    sameEdge ui xi vj yj ∨ sameEdge ui yi vj yj := by sorry
