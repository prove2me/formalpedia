-- Prove2me | Theorems.hex_90.hex_3a.Thm_CutRankHarsanyiExt_spectral_p1_upper_and_quad_bound
-- name    : CutRankHarsanyiExt.spectral_p1_upper_and_quad_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:57:22.629811+00:00
-- url     : https://prove2.me/theorems/903a63ba-1610-5857-95c0-82c179a5a271
-- title:
--   Spectral p1 upper and quad bound: Theorem 5 (Open Problem 1 — Top-Eigenvalue Bound & Quadratic Majorization):
-- statement:
--   Theorem 5 (Open Problem 1 — Top-Eigenvalue Bound & Quadratic Majorization):
--       p_1 <= sum(p) - (sum(q) - q_1) and a^2 + b^2 <= U^2 + (S - U)^2 for a, b <= U, a + b = S.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CutRankHarsanyiExt.spectral_p1_upper_and_quad_bound` from `lean/CutRankHarsanyiExt.lean` (`ARR-2026-7PV9NXE7YA94TSDS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean#L211-L239

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem CutRankHarsanyiExt.spectral_p1_upper_and_quad_bound
    (p1 q1 : Int) (pRest qRest : List Int)
    (hdomRest : Dom pRest qRest)
    (U S a b : Int)
    (haU : a ≤ U) (hbU : b ≤ U) (habS : a + b = S) :
    p1 ≤ sumInt (p1 :: pRest) - (sumInt (q1 :: qRest) - q1) ∧
    a * a + b * b ≤ U * U + (S - U) * (S - U) := by sorry
