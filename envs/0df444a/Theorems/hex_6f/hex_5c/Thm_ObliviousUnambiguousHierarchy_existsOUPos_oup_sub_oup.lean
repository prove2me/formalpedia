-- Prove2me | Theorems.hex_6f.hex_5c.Thm_ObliviousUnambiguousHierarchy_existsOUPos_oup_sub_oup
-- name    : ObliviousUnambiguousHierarchy.existsOUPos_oup_sub_oup
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T11:59:17.145361+00:00
-- url     : https://prove2.me/theorems/6f5cc9fa-7b06-5ef6-a628-14a11decbb71
-- title:
--   Exists OUPos oup sub oup: Theorem 2.1(i): Exact language-level idempotency `∃^{ou}_{≥1} · OUP ⊆ OUP`
-- statement:
--   Theorem 2.1(i): Exact language-level idempotency `∃^{ou}_{≥1} · OUP ⊆ OUP`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.existsOUPos_oup_sub_oup` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L146-L176

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.existsOUPos_oup_sub_oup (B : VerifierBase) {L : Lang} (h : ExistsOUPos B (InOUP B) L) :
    InOUP B L := by sorry
