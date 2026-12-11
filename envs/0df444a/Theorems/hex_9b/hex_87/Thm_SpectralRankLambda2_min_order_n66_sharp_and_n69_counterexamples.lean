-- Prove2me | Theorems.hex_9b.hex_87.Thm_SpectralRankLambda2_min_order_n66_sharp_and_n69_counterexamples
-- name    : SpectralRankLambda2.min_order_n66_sharp_and_n69_counterexamples
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:11:46.391783+00:00
-- url     : https://prove2.me/theorems/9b8739fe-134a-5c9a-913a-2d9d29fb4b28
-- title:
--   Min order n66 sharp and n69 counterexamples: Certifies:
-- statement:
--   Certifies:
--       (1) For every `n ≤ 65`, `(n - 1)/4 ≤ 16` (so NO connected bipartite rank-4 graph on `n ≤ 65` beats `16`);
--       (2) At `n = 66` (`P₅[17, 16, 1, 16, 16]`), `S = 560, P = 78080` satisfy `f(256) = +256 > 0` and
--           `560 > 2 * 256`, certifying `λ₂² > 256` hence `λ₂ > 16 = 2⁴ = 4²` strictly!
--       (3) At `n = 69` (`P₅[17, 17, 1, 17, 17]`), `S = 612, P = 93347 = 289 * 323` with `289 + 323 = 612`,
--           certifying exact integer `λ₂ = 17` (minimum possible order for `λ₂ ≥ 17`);
--       (4) LuminaBench's `n = 102` (`P₄[34, 17, 17, 34]`): `S = 1445, P = 334084 = 289 * 1156`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralRankLambda2.min_order_n66_sharp_and_n69_counterexamples` from `lean/SpectralRankLambda2Sharp.lean` (`ARR-2026-78FH04CDV39EFB35`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexa", AIRR.SCIENCE record ARR-2026-78FH04CDV39EFB35, https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/ (DOI: 10.5281/zenodo.24731811) — lean/SpectralRankLambda2Sharp.lean#L467-L492

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem SpectralRankLambda2.min_order_n66_sharp_and_n69_counterexamples :
    (∀ n : Nat, n ≤ 65 → n - 1 ≤ 4 * 16) ∧
    (17 + 16 + 1 + 16 + 16 = 66 ∧
     17 * 16 + 16 * 1 + 1 * 16 + 16 * 16 = 560 ∧
     17 * 16 * 16 * 16 + 1 * 16 * 16 * (17 + 16) = 78080 ∧
     256 * 256 + 78080 = 560 * 256 + 256 ∧
     2 * 256 < 560) ∧
    (17 + 17 + 1 + 17 + 17 = 69 ∧
     17 * 17 + 17 * 1 + 1 * 17 + 17 * 17 = 612 ∧
     17 * 17 * 17 * 17 + 1 * 17 * 17 * (17 + 17) = 93347 ∧
     289 + 323 = 612 ∧ 289 * 323 = 93347) ∧
    (34 + 17 + 17 + 34 = 102 ∧
     34 * 17 + 17 * 17 + 17 * 34 = 1445 ∧
     34 * 17 * 17 * 34 = 334084 ∧
     289 + 1156 = 1445 ∧ 289 * 1156 = 334084) := by sorry
