-- Prove2me | Theorems.hex_6d.hex_14.Thm_CutRankHarsanyiExt_chain_suffix_shifted_le
-- name    : CutRankHarsanyiExt.chain_suffix_shifted_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:57:07.890095+00:00
-- url     : https://prove2.me/theorems/6d147bf8-af01-5f9d-b2d5-e65846ddac89
-- title:
--   Chain suffix shifted le: Suffix alternating inequality for a shift-1 interlaced chain:
-- statement:
--   Suffix alternating inequality for a shift-1 interlaced chain:
--       for every r >= 1, sum_{j >= r+1} x_j <= sum_{j >= r} y_j.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CutRankHarsanyiExt.chain_suffix_shifted_le` from `lean/CutRankHarsanyiExt.lean` (`ARR-2026-7PV9NXE7YA94TSDS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean#L136-L161

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem CutRankHarsanyiExt.chain_suffix_shifted_le :
    ∀ (r : Nat) (x y : List Int), ChainInterlace x y →
      sumInt x - takeSum (r + 1) x ≤ sumInt y - takeSum r y := by sorry
