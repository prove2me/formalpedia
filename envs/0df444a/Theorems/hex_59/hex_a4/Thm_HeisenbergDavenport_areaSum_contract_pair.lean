-- Prove2me | Theorems.hex_59.hex_a4.Thm_HeisenbergDavenport_areaSum_contract_pair
-- name    : HeisenbergDavenport.areaSum_contract_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:02:33.710803+00:00
-- url     : https://prove2.me/theorems/59a466ff-d528-5ab3-bfe8-e688729fd77f
-- title:
--   Area Sum contract pair: Algebraic core of Lemma 1 (Order-Value Growth):
-- statement:
--   Algebraic core of Lemma 1 (Order-Value Growth):
--       Replacing `(u + w)` at any position in an ordering by `(u, w)` vs `(w, u)` shifts
--       the signed area `areaSum` by `+det(u, w)` vs `-det(u, w)` (leaving all cross-terms
--       with `pre` and `post` invariant).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergDavenport.areaSum_contract_pair` from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L243-L280

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.areaSum_contract_pair (pre post : List HElem) (u w : HElem) :
    areaSum (pre ++ [u, w] ++ post) =
        areaSum (pre ++ [⟨u.x + w.x, u.y + w.y, 0⟩] ++ post) + det2 u w ∧
    areaSum (pre ++ [w, u] ++ post) =
        areaSum (pre ++ [⟨u.x + w.x, u.y + w.y, 0⟩] ++ post) - det2 u w := by sorry
