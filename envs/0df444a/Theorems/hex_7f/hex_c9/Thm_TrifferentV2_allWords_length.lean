-- Prove2me | Theorems.hex_7f.hex_c9.Thm_TrifferentV2_allWords_length
-- name    : TrifferentV2.allWords_length
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:25:01.768778+00:00
-- url     : https://prove2.me/theorems/7fc97649-3731-5e74-b703-ff22c9e3483a
-- title:
--   All Words length (ARR-2026-2CVQQQDQ0N9S3TDX)
-- statement:
--   Formalized theorem `TrifferentV2.allWords_length` from **Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lean 4** (`ARR-2026-2CVQQQDQ0N9S3TDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L216-L221

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.allWords_length (n : Nat) : (allWords n).length = 3 ^ n := by sorry
