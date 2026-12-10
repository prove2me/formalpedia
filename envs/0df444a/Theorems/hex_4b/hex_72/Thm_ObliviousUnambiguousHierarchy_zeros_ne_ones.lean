-- Prove2me | Theorems.hex_4b.hex_72.Thm_ObliviousUnambiguousHierarchy_zeros_ne_ones
-- name    : ObliviousUnambiguousHierarchy.zeros_ne_ones
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T10:30:15.106489+00:00
-- url     : https://prove2.me/theorems/4b72eae9-161e-5366-8356-95f9447cac6e
-- title:
--   Zeros ne ones (ARR-2026-55XADDGK3Q8TES2E)
-- statement:
--   Formalized theorem `ObliviousUnambiguousHierarchy.zeros_ne_ones` from **Certified Verification of Input-Oblivious Unambiguous Hierarchies** (`ARR-2026-55XADDGK3Q8TES2E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L32-L38

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.zeros_ne_ones {n : Nat} (hn : 1 ≤ n) : zeros n ≠ ones n := by sorry
