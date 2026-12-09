-- Prove2me | Theorems.hex_78.hex_6a.Thm_CutRankHarsanyiExt_takeSum_nil
-- name    : CutRankHarsanyiExt.takeSum_nil
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:55:51.567354+00:00
-- url     : https://prove2.me/theorems/786a153f-e467-5cbb-9f7a-4f7a13273557
-- title:
--   Take Sum nil (ARR-2026-7PV9NXE7YA94TSDS)
-- statement:
--   Formalized theorem `CutRankHarsanyiExt.takeSum_nil` from **Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions** (`ARR-2026-7PV9NXE7YA94TSDS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CutRankHarsanyiExt.lean` (`ARR-2026-7PV9NXE7YA94TSDS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean#L121-L123

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem CutRankHarsanyiExt.takeSum_nil : ∀ k : Nat, takeSum k [] = 0 := by sorry
