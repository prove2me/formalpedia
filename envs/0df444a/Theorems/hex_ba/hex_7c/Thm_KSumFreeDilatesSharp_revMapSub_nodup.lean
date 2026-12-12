-- Prove2me | Theorems.hex_ba.hex_7c.Thm_KSumFreeDilatesSharp_revMapSub_nodup
-- name    : KSumFreeDilatesSharp.revMapSub_nodup
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:18:20.893747+00:00
-- url     : https://prove2.me/theorems/ba7ccb0b-478d-59c8-ab59-a4c16b211648
-- title:
--   Rev Map Sub nodup (ARR-2026-57BP7YTQM8956TRP)
-- statement:
--   Formalized theorem `KSumFreeDilatesSharp.revMapSub_nodup` from **Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Continuous 3-Sum-Free Sets, and Machine-Certified Audit of Hegarty-Ognissanti** (`ARR-2026-57BP7YTQM8956TRP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L340-L356

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.revMapSub_nodup (twoS : Nat) : ∀ (xs : List Nat),
    listNodup xs → (∀ b, b ∈ xs → b ≤ twoS) → listNodup (revMapSub twoS xs) := by sorry
