-- Prove2me | Theorems.hex_da.hex_70.Thm_ObliviousUnambiguousHierarchy_soup_iff_oup_inter_coOUP
-- name    : ObliviousUnambiguousHierarchy.soup_iff_oup_inter_coOUP
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T15:15:58.437458+00:00
-- url     : https://prove2.me/theorems/da705b00-fd15-5371-a43c-16749643e764
-- title:
--   Soup iff oup inter co OUP: Theorem 2.1(v): Exact relativizable language-class equality `SOUP = OUP ∩ co-OUP`
-- statement:
--   Theorem 2.1(v): Exact relativizable language-class equality `SOUP = OUP ∩ co-OUP`
--       (Hirsch Prop. 6.6 mechanized bidirectionally on real languages `L : Lang`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.soup_iff_oup_inter_coOUP` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L376-L518

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.soup_iff_oup_inter_coOUP (B : VerifierBase) (L : Lang) :
    InSOUP B L ↔ InOUP B L ∧ InCoOUP B L := by sorry
