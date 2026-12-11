-- Prove2me | Theorems.hex_74.hex_22.Thm_SpectralRankLambda2_p5_root_sandwich_negative_square_identity
-- name    : SpectralRankLambda2.p5_root_sandwich_negative_square_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:11:30.319338+00:00
-- url     : https://prove2.me/theorems/7422c9ff-ed66-54cc-b1d6-276ae4f59dfa
-- title:
--   P5 root sandwich negative square identity: Textbook root-sandwich identity for `P₅[w₀, w₁, w₂, w₃, w₄]`:
-- statement:
--   Textbook root-sandwich identity for `P₅[w₀, w₁, w₂, w₃, w₄]`:
--       evaluating `f(t) = t² - S*t + P` at `t* = w₁*w₃*(w₀ + w₄)/(w₁ + w₃)` yields
--       `(w₁ + w₃)² * f(t*) = -w₁ * w₃ * (w₀*w₁ - w₃*w₄)² ≤ 0` identically (independent of `w₂`!),
--       forcing `λ₂²(P₅[w]) ≤ t*` unconditionally.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralRankLambda2.p5_root_sandwich_negative_square_identity` from `lean/SpectralRankLambda2Sharp.lean` (`ARR-2026-78FH04CDV39EFB35`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexa", AIRR.SCIENCE record ARR-2026-78FH04CDV39EFB35, https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/ (DOI: 10.5281/zenodo.24731811) — lean/SpectralRankLambda2Sharp.lean#L47-L121

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem SpectralRankLambda2.p5_root_sandwich_negative_square_identity
    (w0 w1 w2 w3 w4 : Int) :
    let S := w0 * w1 + w1 * w2 + w2 * w3 + w3 * w4
    let P := w0 * w1 * w3 * w4 + w2 * w1 * w3 * (w0 + w4)
    let denom := w1 + w3
    let tNum := w1 * w3 * (w0 + w4)
    tNum * tNum - S * tNum * denom + P * denom * denom =
      -(w1 * w3 * ((w0 * w1 - w3 * w4) * (w0 * w1 - w3 * w4))) := by sorry
