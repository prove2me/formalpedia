-- Prove2me | Theorems.hex_75.hex_34.Thm_TrifferentV2_sumNat_const
-- name    : TrifferentV2.sumNat_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:24:24.761662+00:00
-- url     : https://prove2.me/theorems/75344951-1ca7-5612-96a8-e2da7055fdbe
-- title:
--   Sum Nat const (ARR-2026-2CVQQQDQ0N9S3TDX)
-- statement:
--   Formalized theorem `TrifferentV2.sumNat_const` from **Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lean 4** (`ARR-2026-2CVQQQDQ0N9S3TDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L51-L57

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by sorry
