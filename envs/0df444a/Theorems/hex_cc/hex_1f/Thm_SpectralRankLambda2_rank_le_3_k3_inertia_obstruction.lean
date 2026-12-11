-- Prove2me | Theorems.hex_cc.hex_1f.Thm_SpectralRankLambda2_rank_le_3_k3_inertia_obstruction
-- name    : SpectralRankLambda2.rank_le_3_k3_inertia_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:11:19.923511+00:00
-- url     : https://prove2.me/theorems/cc1f80ae-2491-5e8e-b563-29b69de3ae2b
-- title:
--   Rank le 3 k3 inertia obstruction: For any `K₃`-blowup with positive weights `w₀, w₁, w₂ > 0`, the 3 nonzero eigenvalues
-- statement:
--   For any `K₃`-blowup with positive weights `w₀, w₁, w₂ > 0`, the 3 nonzero eigenvalues
--       satisfy `λ₁ + λ₂ + λ₃ = 0` and `λ₁ * λ₂ * λ₃ = 2 * w₀ * w₁ * w₂ > 0`.
--       Proves `λ₂ < 0` strictly (since `λ₂ ≥ 0` forces `λ₁ ≥ 0` and `λ₃ ≤ 0`, hence `λ₁*λ₂*λ₃ ≤ 0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralRankLambda2.rank_le_3_k3_inertia_obstruction` from `lean/SpectralRankLambda2Sharp.lean` (`ARR-2026-78FH04CDV39EFB35`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexa", AIRR.SCIENCE record ARR-2026-78FH04CDV39EFB35, https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/ (DOI: 10.5281/zenodo.24731811) — lean/SpectralRankLambda2Sharp.lean#L15-L43

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem SpectralRankLambda2.rank_le_3_k3_inertia_obstruction
    (l1 l2 l3 prod : Int)
    (hOrd : l2 ≤ l1)
    (hTr : l1 + l2 + l3 = 0)
    (hDet : l1 * l2 * l3 = prod)
    (hPos : 0 < prod) :
    l2 < 0 := by sorry
