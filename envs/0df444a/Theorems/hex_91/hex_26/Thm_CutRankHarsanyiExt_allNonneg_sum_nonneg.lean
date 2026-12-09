-- Prove2me | Theorems.hex_91.hex_26.Thm_CutRankHarsanyiExt_allNonneg_sum_nonneg
-- name    : CutRankHarsanyiExt.allNonneg_sum_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:55:17.857883+00:00
-- url     : https://prove2.me/theorems/9126c49a-90d1-5a73-9f98-8906cfc1398c
-- title:
--   All Nonneg sum nonneg (ARR-2026-7PV9NXE7YA94TSDS)
-- statement:
--   Formalized theorem `CutRankHarsanyiExt.allNonneg_sum_nonneg` from **Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions** (`ARR-2026-7PV9NXE7YA94TSDS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CutRankHarsanyiExt.lean` (`ARR-2026-7PV9NXE7YA94TSDS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean#L80-L85

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem CutRankHarsanyiExt.allNonneg_sum_nonneg : ∀ l : List Int, AllNonneg l → 0 ≤ sumInt l := by sorry
