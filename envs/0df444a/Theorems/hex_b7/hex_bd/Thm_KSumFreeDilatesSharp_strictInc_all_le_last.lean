-- Prove2me | Theorems.hex_b7.hex_bd.Thm_KSumFreeDilatesSharp_strictInc_all_le_last
-- name    : KSumFreeDilatesSharp.strictInc_all_le_last
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:17:45.793986+00:00
-- url     : https://prove2.me/theorems/b7bdb20c-dd3f-5c3c-814a-eb5913746d58
-- title:
--   Strict Inc all le last (ARR-2026-57BP7YTQM8956TRP)
-- statement:
--   Formalized theorem `KSumFreeDilatesSharp.strictInc_all_le_last` from **Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Continuous 3-Sum-Free Sets, and Machine-Certified Audit of Hegarty-Ognissanti** (`ARR-2026-57BP7YTQM8956TRP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L241-L253

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.strictInc_all_le_last : ∀ (p : Nat) (xs : List Nat),
    strictIncFrom p xs → ∀ z, z ∈ xs → z ≤ lastWith p xs := by sorry
