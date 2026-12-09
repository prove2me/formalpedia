-- Prove2me | Theorems.hex_a9.hex_e7.Thm_CutRankHarsanyiExt_interlacing_lower_convex_decomp
-- name    : CutRankHarsanyiExt.interlacing_lower_convex_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:56:06.408483+00:00
-- url     : https://prove2.me/theorems/a9e779f6-c109-55ad-9576-ffeaeca45815
-- title:
--   Interlacing lower convex decomp: Theorem 1 (Open Problem 1 — Lower Bound Convex Decomposition):
-- statement:
--   Theorem 1 (Open Problem 1 — Lower Bound Convex Decomposition):
--       p_k >= q_k gives nonnegative residual Delta = p - q with sum(Delta) = sum(p) - sum(q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CutRankHarsanyiExt.interlacing_lower_convex_decomp` from `lean/CutRankHarsanyiExt.lean` (`ARR-2026-7PV9NXE7YA94TSDS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean#L163-L173

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem CutRankHarsanyiExt.interlacing_lower_convex_decomp :
    ∀ p q : List Int, Dom p q →
      AllNonneg (subList p q) ∧ sumInt (subList p q) = sumInt p - sumInt q := by sorry
