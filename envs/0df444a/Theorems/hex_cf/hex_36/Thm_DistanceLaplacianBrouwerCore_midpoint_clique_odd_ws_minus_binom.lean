-- Prove2me | Theorems.hex_cf.hex_36.Thm_DistanceLaplacianBrouwerCore_midpoint_clique_odd_ws_minus_binom
-- name    : DistanceLaplacianBrouwerCore.midpoint_clique_odd_ws_minus_binom
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:00:25.726371+00:00
-- url     : https://prove2.me/theorems/cf362386-99ba-5962-bddb-0d4bf2ad8ac6
-- title:
--   Midpoint clique odd ws minus binom: Exact cleared-denominator identity for odd-diameter midpoint-clique G(2M+1, a) (Theorem 1.4)
-- statement:
--   Exact cleared-denominator identity for odd-diameter midpoint-clique G(2M+1, a) (Theorem 1.4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianBrouwerCore.midpoint_clique_odd_ws_minus_binom` from `src/lean/DistanceLaplacianBrouwerCore.lean` (`ARR-2026-5VQH8XHREM9JRBJD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Refutation, Exact Continuum Excess, and Sharp Diameter Thresholds for the Distance Laplacian Brouwer Conjecture", AIRR.SCIENCE record ARR-2026-5VQH8XHREM9JRBJD, https://airr.science/papers/ARR-2026-5VQH8XHREM9JRBJD/ (DOI: 10.5281/zenodo.24731163) â€” src/lean/DistanceLaplacianBrouwerCore.lean#L361-L419

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem DistanceLaplacianBrouwerCore.midpoint_clique_odd_ws_minus_binom (p h : Nat) :
    2 * (p * p * p - p) + 6 * p * p * (p + 2 * h + 2) + 6 * p =
    (2 * p) * (2 * p + 1) * (2 * p + 2) + 12 * h * (p * p) := by sorry
