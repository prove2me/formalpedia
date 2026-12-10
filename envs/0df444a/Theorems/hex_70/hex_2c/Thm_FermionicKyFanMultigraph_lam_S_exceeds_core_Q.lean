-- Prove2me | Theorems.hex_70.hex_2c.Thm_FermionicKyFanMultigraph_lam_S_exceeds_core_Q
-- name    : FermionicKyFanMultigraph.lam_S_exceeds_core_Q
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:36:28.012778+00:00
-- url     : https://prove2.me/theorems/702c3c60-5658-5d68-a877-344266ed43c8
-- title:
--   Lam S exceeds core Q: Exact value P_S(r, a, lam_core_Q) < 0 (cleared by 2):
-- statement:
--   Exact value P_S(r, a, lam_core_Q) < 0 (cleared by 2):
--       z^2 - r*(r*a - 1)*z - 2*a*r^4 = - r^3 * ((a - 1)*r + 1) for z = r*(r*a + r - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.lam_S_exceeds_core_Q` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L232-L238

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.lam_S_exceeds_core_Q (r a : Int) :
    let z := r * (r * a + r - 1)
    z * z - r * (r * a - 1) * z - 2 * a * r * r * r * r
    = - r * r * r * ((a - 1) * r + 1) := by sorry
