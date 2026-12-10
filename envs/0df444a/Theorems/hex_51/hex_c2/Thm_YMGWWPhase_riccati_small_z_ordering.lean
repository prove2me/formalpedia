-- Prove2me | Theorems.hex_51.hex_c2.Thm_YMGWWPhase_riccati_small_z_ordering
-- name    : YMGWWPhase.riccati_small_z_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:45:16.929695+00:00
-- url     : https://prove2.me/theorems/51c24824-b0a3-559b-b8d4-758c9a3b4ccb
-- title:
--   Riccati small z ordering: Riccati initial-condition separation: for all k >= 1, 2*k < 2*(k + 1)
-- statement:
--   Riccati initial-condition separation: for all k >= 1, 2*k < 2*(k + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMGWWPhase.riccati_small_z_ordering` from `src/lean/GWWPhaseCerts.lean` (`ARR-2026-5NV93DX2G88CMRGR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wad", AIRR.SCIENCE record ARR-2026-5NV93DX2G88CMRGR, https://airr.science/papers/ARR-2026-5NV93DX2G88CMRGR/ (DOI: 10.5281/zenodo.24646265) — src/lean/GWWPhaseCerts.lean#L52-L53

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem YMGWWPhase.riccati_small_z_ordering (k : Nat) (_hk : k >= 1) : 2 * k < 2 * (k + 1) := by sorry
