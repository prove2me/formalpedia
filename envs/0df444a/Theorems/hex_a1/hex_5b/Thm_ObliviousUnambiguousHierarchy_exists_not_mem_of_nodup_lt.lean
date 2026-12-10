-- Prove2me | Theorems.hex_a1.hex_5b.Thm_ObliviousUnambiguousHierarchy_exists_not_mem_of_nodup_lt
-- name    : ObliviousUnambiguousHierarchy.exists_not_mem_of_nodup_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:35:11.651511+00:00
-- url     : https://prove2.me/theorems/a15b0c8a-dda5-5926-8799-a53043845863
-- title:
--   Exists not mem of nodup lt: Pigeonhole on nodup lists: if `U` has no duplicates and `Q.length < U.length`,
-- statement:
--   Pigeonhole on nodup lists: if `U` has no duplicates and `Q.length < U.length`,
--       there exists an element `s ∈ U` not belonging to `Q`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.exists_not_mem_of_nodup_lt` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L763-L786

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.exists_not_mem_of_nodup_lt {α : Type} [DecidableEq α] :
    ∀ (U Q : List α), U.Nodup → Q.length < U.length → ∃ s ∈ U, s ∉ Q := by sorry
