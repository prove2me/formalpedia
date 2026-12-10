-- Prove2me | Theorems.hex_8a.hex_7c.Thm_ObliviousUnambiguousHierarchy_single_loose_query_guarded
-- name    : ObliviousUnambiguousHierarchy.single_loose_query_guarded
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:33:19.520794+00:00
-- url     : https://prove2.me/theorems/8a7c8f7d-eb73-5e91-a577-2beece188d94
-- title:
--   Single loose query guarded: Theorem 4.1(i): Real Semantic Single-Loose-Query Guardedness (Hirsch Lem. 6.4)
-- statement:
--   Theorem 4.1(i): Real Semantic Single-Loose-Query Guardedness (Hirsch Lem. 6.4).
--       Let `M` be a 1-query oracle machine making query `q x` and computing `post x (O (q x))`.
--       If `M` is out-of-promise-invariant across all consistent oracles `O` of `Π` and the query
--       answer actually matters on `x` (`post x false ≠ post x true`), then `q x` MUST lie inside
--       the promise `Prob.yes (q x) ∨ Prob.no (q x)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.single_loose_query_guarded` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L638-L678

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.single_loose_query_guarded (Prob : PromiseProb) (q : BitStr → BitStr)
    (post : BitStr → Bool → Bool) (x : BitStr)
    (hInv : ∀ O1 O2, Consistent Prob O1 → Consistent Prob O2 → post x (O1 (q x)) = post x (O2 (q x)))
    (hMatters : post x false ≠ post x true) :
    InPromise Prob (q x) := by sorry
