-- Prove2me | Theorems.hex_6d.hex_48.Thm_EigenvalueLocalizationRootGeometry_newton_maclaurin_dual_km1_sos_all_N
-- name    : EigenvalueLocalizationRootGeometry.newton_maclaurin_dual_km1_sos_all_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:03:22.611902+00:00
-- url     : https://prove2.me/theorems/6d48ed6a-6b4d-5362-b971-33544404367f
-- title:
--   Newton maclaurin dual km1 sos all N: **Theorem 24** (`newton_maclaurin_dual_km1_sos_all_N`):
-- statement:
--   **Theorem 24** (`newton_maclaurin_dual_km1_sos_all_N`):
--       Exact all-`N` (`N ≥ 1`) dual Newton-Maclaurin `k = N - 1` log-concavity SOS identity for ALL
--       real roots `r : Nat → Int` (including zero and negative roots, zero division!):
--       writing `e_{N-1} = ∑_i prodExcept r i N`, `e_{N-2} = ∑_{i<j} prodExcept2 r i j N`, `e_N = prod1 r N`,
--       `(N - 1) * e_{N-1}^2 - 2 * N * e_{N-2} * e_N
--        = ∑_{1 ≤ i < j ≤ N} (prodExcept2 r i j N)^2 * (r_i - r_j)^2 ≥ 0`,
--       proving `E_{N-1}(r)^2 ≥ E_{N-2}(r) * E_N(r)` for every `N ≥ 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.newton_maclaurin_dual_km1_sos_all_N` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1539-L1606

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.newton_maclaurin_dual_km1_sos_all_N (r : Nat → Int) (N : Nat) :
    let eNm1 := sum1 (fun i => prodExcept r i N) N;
    let eNm2 := sumPairs (fun i j => prodExcept2 r i j N) N;
    let eN := prod1 r N;
    ((N : Int) - 1) * eNm1 ^ 2 - 2 * (N : Int) * eNm2 * eN
      = sumPairs (fun i j => prodExcept2 r i j N ^ 2 * (r i - r j) ^ 2) N ∧
    2 * (N : Int) * eNm2 * eN ≤ ((N : Int) - 1) * eNm1 ^ 2 := by sorry
