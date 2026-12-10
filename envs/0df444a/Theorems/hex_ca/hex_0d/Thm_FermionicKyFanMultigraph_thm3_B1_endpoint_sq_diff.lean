-- Prove2me | Theorems.hex_ca.hex_0d.Thm_FermionicKyFanMultigraph_thm3_B1_endpoint_sq_diff
-- name    : FermionicKyFanMultigraph.thm3_B1_endpoint_sq_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:34:47.616398+00:00
-- url     : https://prove2.me/theorems/ca0d8be5-da01-525e-bca4-571522c94fd3
-- title:
--   Thm3 B1 endpoint sq diff: Case B1 corner positivity: (L + 2*t)^2 - 4*(L^2 + t^2) = L*(4*t - 3*L)
-- statement:
--   Case B1 corner positivity: (L + 2*t)^2 - 4*(L^2 + t^2) = L*(4*t - 3*L).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.thm3_B1_endpoint_sq_diff` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L73-L76

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.thm3_B1_endpoint_sq_diff (L t : Int) :
    (L + 2 * t) * (L + 2 * t) - 4 * (L * L + t * t) = L * (4 * t - 3 * L) := by sorry
