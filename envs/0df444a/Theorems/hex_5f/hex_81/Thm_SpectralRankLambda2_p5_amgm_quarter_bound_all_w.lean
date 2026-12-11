-- Prove2me | Theorems.hex_5f.hex_81.Thm_SpectralRankLambda2_p5_amgm_quarter_bound_all_w
-- name    : SpectralRankLambda2.p5_amgm_quarter_bound_all_w
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:12:11.986767+00:00
-- url     : https://prove2.me/theorems/5f81524b-573b-5357-bc56-6970bdb1fb90
-- title:
--   P5 amgm quarter bound all w: Exact AM–GM chain proving `t* ≤ ((n - w₂)/4)²` in pure `Nat` arithmetic:
-- statement:
--   Exact AM–GM chain proving `t* ≤ ((n - w₂)/4)²` in pure `Nat` arithmetic:
--       `16 * w₁ * w₃ * (w₀ + w₄) ≤ (w₁ + w₃) * (w₀ + w₁ + w₃ + w₄)²`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralRankLambda2.p5_amgm_quarter_bound_all_w` from `lean/SpectralRankLambda2Sharp.lean` (`ARR-2026-78FH04CDV39EFB35`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexa", AIRR.SCIENCE record ARR-2026-78FH04CDV39EFB35, https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/ (DOI: 10.5281/zenodo.24731811) — lean/SpectralRankLambda2Sharp.lean#L162-L185

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem SpectralRankLambda2.p5_amgm_quarter_bound_all_w (w0 w1 w3 w4 : Nat) :
    16 * (w1 * w3 * (w0 + w4)) ≤ (w1 + w3) * ((w0 + w1 + w3 + w4) * (w0 + w1 + w3 + w4)) := by sorry
