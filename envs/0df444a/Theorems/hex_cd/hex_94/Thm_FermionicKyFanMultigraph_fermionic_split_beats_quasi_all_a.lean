-- Prove2me | Theorems.hex_cd.hex_94.Thm_FermionicKyFanMultigraph_fermionic_split_beats_quasi_all_a
-- name    : FermionicKyFanMultigraph.fermionic_split_beats_quasi_all_a
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:36:51.463679+00:00
-- url     : https://prove2.me/theorems/cd94037d-a7d5-5593-bdc3-a07d3bfbb2ee
-- title:
--   Fermionic split beats quasi all a (ARR-2026-48EN6YYJ0D9178DD)
-- statement:
--   Formalized theorem `FermionicKyFanMultigraph.fermionic_split_beats_quasi_all_a` from **Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Complete Optimality** (`ARR-2026-48EN6YYJ0D9178DD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L157-L160

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.fermionic_split_beats_quasi_all_a (a : Int) (ha : 1 ≤ a) :
    0 < 49 * (4 * a * a + 28 * a + 1) - (14 * a + 25) * (14 * a + 25) := by sorry
