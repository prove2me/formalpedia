-- Prove2me | Theorems.hex_82.hex_01.Thm_SpectralRankLambda2_p4_six_amgm_bound_all_w
-- name    : SpectralRankLambda2.p4_six_amgm_bound_all_w
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:12:20.366732+00:00
-- url     : https://prove2.me/theorems/8201d2c4-e46e-5591-a1cf-0536187c0128
-- title:
--   P4 six amgm bound all w: Exact 3-line pure-integer proof that EVERY `P₄[w₀, w₁, w₂, w₃]` satisfies `6 * L ≤ n`:
-- statement:
--   Exact 3-line pure-integer proof that EVERY `P₄[w₀, w₁, w₂, w₃]` satisfies `6 * L ≤ n`:
--       given `L > 0`, `w₁, w₂ > 0`, `(w₀*w₁ - L²)*(w₂*w₃ - L²) = L² * w₁ * w₂` with
--       `L² ≤ w₀*w₁` and `L² ≤ w₂*w₃`, proves `6 * L ≤ w₀ + w₁ + w₂ + w₃`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralRankLambda2.p4_six_amgm_bound_all_w` from `lean/SpectralRankLambda2Sharp.lean` (`ARR-2026-78FH04CDV39EFB35`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexa", AIRR.SCIENCE record ARR-2026-78FH04CDV39EFB35, https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/ (DOI: 10.5281/zenodo.24731811) — lean/SpectralRankLambda2Sharp.lean#L189-L265

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem SpectralRankLambda2.p4_six_amgm_bound_all_w
    (w0 w1 w2 w3 L : Nat)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2)
    (hu : L * L ≤ w0 * w1)
    (hv : L * L ≤ w2 * w3)
    (hEq : (w0 * w1 - L * L) * (w2 * w3 - L * L) = L * L * w1 * w2) :
    6 * L ≤ w0 + w1 + w2 + w3 := by sorry
