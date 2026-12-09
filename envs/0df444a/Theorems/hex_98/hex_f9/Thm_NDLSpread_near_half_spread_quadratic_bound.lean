-- Prove2me | Theorems.hex_98.hex_f9.Thm_NDLSpread_near_half_spread_quadratic_bound
-- name    : NDLSpread.near_half_spread_quadratic_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:14:33.492421+00:00
-- url     : https://prove2.me/theorems/98f94efe-f7fb-5f2c-9f7f-ad4c3199da66
-- title:
--   Near half spread quadratic bound: Theorem 4 (Exact Near-Half Spread Deficit Bound):
-- statement:
--   Theorem 4 (Exact Near-Half Spread Deficit Bound):
--   For `0 <= eps` and scale `M >= 0`, `(M - 2 * eps)^2 >= M^2 - 4 * M * eps`,
--   i.e. `M^2 - (M - 2 * eps)^2 <= 4 * M * eps` (used to convert `dn - d2 >= 1/2 - eps`
--   linearly into `(1/2)^2 - (dn - d2)^2 <= eps`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.near_half_spread_quadratic_bound` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L112-L139

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.near_half_spread_quadratic_bound (M eps : Int) :
    M * M - (M - 2 * eps) * (M - 2 * eps) = 4 * M * eps - 4 * (eps * eps) ∧
      M * M - (M - 2 * eps) * (M - 2 * eps) ≤ 4 * M * eps := by sorry
