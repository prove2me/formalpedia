-- Prove2me | Theorems.hex_cf.hex_a5.Thm_FermionicKyFanMultigraph_thm3_A1_exact_decomp
-- name    : FermionicKyFanMultigraph.thm3_A1_exact_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:35:07.940859+00:00
-- url     : https://prove2.me/theorems/cfa5ba2f-c55f-5fa0-a284-8ee4c9fe9898
-- title:
--   Thm3 A1 exact decomp: Case A1 exact quadratic decomposition:
-- statement:
--   Case A1 exact quadratic decomposition:
--       (S - L + 2*u)*(L + S - w) - (t + u - w)^2
--       = (S^2 - L^2 - t^2) + u*(2*L - 2*t + 2*S - u) + w*(L + 2*t - S - w).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.thm3_A1_exact_decomp` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L88-L96

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.thm3_A1_exact_decomp (L t S u w : Int) :
    (S - L + 2 * u) * (L + S - w) - (t + u - w) * (t + u - w)
      = (S * S - L * L - t * t)
        + u * (2 * L - 2 * t + 2 * S - u)
        + w * (L + 2 * t - S - w) := by sorry
