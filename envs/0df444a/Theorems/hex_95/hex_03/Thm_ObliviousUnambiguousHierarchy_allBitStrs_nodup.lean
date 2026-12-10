-- Prove2me | Theorems.hex_95.hex_03.Thm_ObliviousUnambiguousHierarchy_allBitStrs_nodup
-- name    : ObliviousUnambiguousHierarchy.allBitStrs_nodup
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:36:32.568486+00:00
-- url     : https://prove2.me/theorems/95030a9e-e59c-518a-939e-80bf74100864
-- title:
--   All Bit Strs nodup (ARR-2026-55XADDGK3Q8TES2E)
-- statement:
--   Formalized theorem `ObliviousUnambiguousHierarchy.allBitStrs_nodup` from **Certified Verification of Input-Oblivious Unambiguous Hierarchies** (`ARR-2026-55XADDGK3Q8TES2E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L749-L761

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.allBitStrs_nodup : ∀ (n : Nat), (allBitStrs n).Nodup := by sorry
