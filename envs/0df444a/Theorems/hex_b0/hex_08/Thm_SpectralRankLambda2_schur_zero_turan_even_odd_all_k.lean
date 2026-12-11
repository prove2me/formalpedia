-- Prove2me | Theorems.hex_b0.hex_08.Thm_SpectralRankLambda2_schur_zero_turan_even_odd_all_k
-- name    : SpectralRankLambda2.schur_zero_turan_even_odd_all_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:11:54.711609+00:00
-- url     : https://prove2.me/theorems/b008fc9a-d2c1-545e-bbbd-cd408ddec79a
-- title:
--   Schur zero turan even odd all k: Exact all-`k ≥ 2` linear scaling identities for our Schur-zero bridged Turán families:
-- statement:
--   Exact all-`k ≥ 2` linear scaling identities for our Schur-zero bridged Turán families:
--       - Even rank `r = 2k`: `n = 2*k*a + 1`, `λ₂ = (k - 1)*a`, `2*k * λ₂ = (k - 1)*(n - 1)`;
--       - Odd rank `r = 2k + 1`: `n = (2*k² - 1)*m + 1`, equal bridge degrees `(k - 1)*(k*m) = k*((k - 1)*m)`,
--         and `(2*k² - 1) * λ₂ = k*(k - 1)*(n - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralRankLambda2.schur_zero_turan_even_odd_all_k` from `lean/SpectralRankLambda2Sharp.lean` (`ARR-2026-78FH04CDV39EFB35`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexa", AIRR.SCIENCE record ARR-2026-78FH04CDV39EFB35, https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/ (DOI: 10.5281/zenodo.24731811) — lean/SpectralRankLambda2Sharp.lean#L496-L543

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem SpectralRankLambda2.schur_zero_turan_even_odd_all_k (k a m : Nat) (hk : 2 ≤ k) :
    let nEven := 2 * k * a + 1
    let lEven := (k - 1) * a
    let nOdd := k * (k * m) + (k + 1) * ((k - 1) * m) + 1
    let lOdd := k * (k - 1) * m
    2 * k * lEven = (k - 1) * (nEven - 1) ∧
    (k - 1) * (k * m) = k * ((k - 1) * m) ∧
    nOdd - 1 = (2 * k * k - 1) * m ∧
    (2 * k * k - 1) * lOdd = k * (k - 1) * (nOdd - 1) := by sorry
