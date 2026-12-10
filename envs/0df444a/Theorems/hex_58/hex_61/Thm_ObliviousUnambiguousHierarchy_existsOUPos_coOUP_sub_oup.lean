-- Prove2me | Theorems.hex_58.hex_61.Thm_ObliviousUnambiguousHierarchy_existsOUPos_coOUP_sub_oup
-- name    : ObliviousUnambiguousHierarchy.existsOUPos_coOUP_sub_oup
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:35:36.453145+00:00
-- url     : https://prove2.me/theorems/58615d90-6d0f-50a1-9f23-959464f6a9e3
-- title:
--   Exists OUPos co OUP sub oup: Theorem 2.1(ii): Exact language-level collapse `∃^{ou}_{≥1} · co-OUP ⊆ OUP` (Hirsch Thm. 6.2
-- statement:
--   Theorem 2.1(ii): Exact language-level collapse `∃^{ou}_{≥1} · co-OUP ⊆ OUP` (Hirsch Thm. 6.2
--       sharpened to strict `OUP` when `p n ≥ 1`, mechanized end-to-end on real languages `L : Lang`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.existsOUPos_coOUP_sub_oup` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L178-L315

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.existsOUPos_coOUP_sub_oup (B : VerifierBase) {L : Lang} (h : ExistsOUPos B (InCoOUP B) L) :
    InOUP B L := by sorry
