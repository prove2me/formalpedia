-- Prove2me | Theorems.hex_bc.hex_e5.Thm_UnambiguousHierCore_tallyWord_length_and_injective
-- name    : UnambiguousHierCore.tallyWord_length_and_injective
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:04:29.840027+00:00
-- url     : https://prove2.me/theorems/bce51aa8-74ae-5d4a-9da0-747298669eef
-- title:
--   Tally Word length and injective: Theorem 4 (Universal Tally-Encoding Length Preservation & Injectivity):
-- statement:
--   Theorem 4 (Universal Tally-Encoding Length Preservation & Injectivity):
--       For ALL n, m in Nat: (tallyWord n).length = n, and tallyWord n = tallyWord m -> n = m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnambiguousHierCore.tallyWord_length_and_injective` from `lean/UnambiguousHierCore.lean` (`ARR-2026-68VR3XCP679YZVAR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact Combinatorial Certificates for Input-Oblivious Unambiguous Hierarchies, Krentel Lex-Max OGTD Collapse, and Single-Query Promise Eliminatio", AIRR.SCIENCE record ARR-2026-68VR3XCP679YZVAR, https://airr.science/papers/ARR-2026-68VR3XCP679YZVAR/ (DOI: 10.5281/zenodo.24646501) â€” lean/UnambiguousHierCore.lean#L104-L120

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem UnambiguousHierCore.tallyWord_length_and_injective :
    (∀ n : Nat, (tallyWord n).length = n) ∧
    (∀ n m : Nat, tallyWord n = tallyWord m → n = m) := by sorry
