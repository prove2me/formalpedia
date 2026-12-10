-- Prove2me | Theorems.hex_a9.hex_32.Thm_FermionicKyFanMultigraph_regime3_a2_fails
-- name    : FermionicKyFanMultigraph.regime3_a2_fails
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:36:16.13879+00:00
-- url     : https://prove2.me/theorems/a93242d3-d5db-5bb4-880f-74a9ebfd957e
-- title:
--   Regime3 a2 fails: Regime 3 (r >= 8): fails at a = 2, holds at a = 3 (and hence all a >= 3)
-- statement:
--   Regime 3 (r >= 8): fails at a = 2, holds at a = 3 (and hence all a >= 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.regime3_a2_fails` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L191-L198

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.regime3_a2_fails (r : Int) (hr : 8 ≤ r) :
    2 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) < 0 := by sorry
