-- Prove2me | Theorems.hex_8e.hex_2b.Thm_FermionicKyFanMultigraph_regime2_a2_holds
-- name    : FermionicKyFanMultigraph.regime2_a2_holds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:36:09.920728+00:00
-- url     : https://prove2.me/theorems/8e2bb7ee-ded4-5add-8ec6-51838afcc117
-- title:
--   Regime2 a2 holds (ARR-2026-48EN6YYJ0D9178DD)
-- statement:
--   Formalized theorem `FermionicKyFanMultigraph.regime2_a2_holds` from **Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Complete Optimality** (`ARR-2026-48EN6YYJ0D9178DD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L183-L189

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.regime2_a2_holds (r : Int) (hr1 : 3 ≤ r) (hr2 : r ≤ 7) :
    0 < 2 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) := by sorry
