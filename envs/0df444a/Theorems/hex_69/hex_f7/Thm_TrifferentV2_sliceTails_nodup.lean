-- Prove2me | Theorems.hex_69.hex_f7.Thm_TrifferentV2_sliceTails_nodup
-- name    : TrifferentV2.sliceTails_nodup
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:26:50.018007+00:00
-- url     : https://prove2.me/theorems/69f7625e-082e-5917-94ef-362a6c02b718
-- title:
--   Slice Tails nodup (ARR-2026-2CVQQQDQ0N9S3TDX)
-- statement:
--   Formalized theorem `TrifferentV2.sliceTails_nodup` from **Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lean 4** (`ARR-2026-2CVQQQDQ0N9S3TDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L464-L484

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.sliceTails_nodup (a : Sym) (C : List Word) (hnd : C.Nodup) :
    (sliceTails a C).Nodup := by sorry
