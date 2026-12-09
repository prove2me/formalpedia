-- Prove2me | Theorems.hex_b1.hex_e7.Thm_CutRankHarsanyiExt_dom_takeSum_le
-- name    : CutRankHarsanyiExt.dom_takeSum_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:55:28.388097+00:00
-- url     : https://prove2.me/theorems/b1e751c3-bc9f-522e-88f2-f030cdb7e194
-- title:
--   Dom take Sum le (ARR-2026-7PV9NXE7YA94TSDS)
-- statement:
--   Formalized theorem `CutRankHarsanyiExt.dom_takeSum_le` from **Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions** (`ARR-2026-7PV9NXE7YA94TSDS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CutRankHarsanyiExt.lean` (`ARR-2026-7PV9NXE7YA94TSDS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean#L87-L96

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem CutRankHarsanyiExt.dom_takeSum_le :
    ∀ (k : Nat) (p q : List Int), Dom p q → takeSum k q ≤ takeSum k p := by sorry
