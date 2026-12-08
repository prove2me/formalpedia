-- Prove2me | Theorems.hex_59.hex_15.Thm_UnambiguousHierCore_lex_max_unique_at_base
-- name    : UnambiguousHierCore.lex_max_unique_at_base
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:04:04.534422+00:00
-- url     : https://prove2.me/theorems/5915b7c7-391a-5349-b0f1-9ede10f164cf
-- title:
--   Lex max unique at base: Theorem 2 (Universal k-Query Exact Value Recovery on [0, 2^k)):
-- statement:
--   Theorem 2 (Universal k-Query Exact Value Recovery on [0, 2^k)):
--       For EVERY k in Nat and any two candidates u, v in [lo, lo + 2^k),
--       if u and v agree on every threshold query (u >= t <-> v >= t), then u = v;
--       furthermore, at k = 0, any v in [lo, lo + 2^0) uniquely equals lo!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnambiguousHierCore.lex_max_unique_at_base` from `lean/UnambiguousHierCore.lean` (`ARR-2026-68VR3XCP679YZVAR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact Combinatorial Certificates for Input-Oblivious Unambiguous Hierarchies, Krentel Lex-Max OGTD Collapse, and Single-Query Promise Eliminatio", AIRR.SCIENCE record ARR-2026-68VR3XCP679YZVAR, https://airr.science/papers/ARR-2026-68VR3XCP679YZVAR/ (DOI: 10.5281/zenodo.24646501) â€” lean/UnambiguousHierCore.lean#L54-L61

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem UnambiguousHierCore.lex_max_unique_at_base (lo v : Nat) (hlo : lo ≤ v) (hhi : v < lo + 2 ^ 0) :
    v = lo := by sorry
