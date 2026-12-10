-- Prove2me | Theorems.hex_98.hex_a8.Thm_FermionicKyFanMultigraph_C_Q_fermionic
-- name    : FermionicKyFanMultigraph.C_Q_fermionic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:35:33.901469+00:00
-- url     : https://prove2.me/theorems/98a89910-3eb1-57e5-a392-efc6f66b1fad
-- title:
--   C Q fermionic: Exact fermionic specialization (r = 2): C_Q(2, a, lam) = 8*(4*lam^3 - 8*a*lam^2 - (24*a-3)*lam + (18*a-9))
-- statement:
--   Exact fermionic specialization (r = 2): C_Q(2, a, lam) = 8*(4*lam^3 - 8*a*lam^2 - (24*a-3)*lam + (18*a-9)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.C_Q_fermionic` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L138-L142

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.C_Q_fermionic (a lam : Int) :
    C_Q 2 a lam = 8 * (4 * lam * lam * lam - 8 * a * lam * lam - (24 * a - 3) * lam + (18 * a - 9)) := by sorry
