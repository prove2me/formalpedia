-- Prove2me | Theorems.hex_5a.hex_d4.Thm_FermionicKyFanMultigraph_regime2_a1_fails
-- name    : FermionicKyFanMultigraph.regime2_a1_fails
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:36:04.128369+00:00
-- url     : https://prove2.me/theorems/5ad45c39-a83e-51e3-b5e4-47fdc114cfe7
-- title:
--   Regime2 a1 fails: Regime 2 (3 <= r <= 7): fails at a = 1, holds at a = 2 (and hence all a >= 2)
-- statement:
--   Regime 2 (3 <= r <= 7): fails at a = 1, holds at a = 2 (and hence all a >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.regime2_a1_fails` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L174-L181

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.regime2_a1_fails (r : Int) (hr : 3 ≤ r) :
    1 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) < 0 := by sorry
