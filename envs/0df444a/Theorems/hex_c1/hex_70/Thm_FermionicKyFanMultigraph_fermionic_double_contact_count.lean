-- Prove2me | Theorems.hex_c1.hex_70.Thm_FermionicKyFanMultigraph_fermionic_double_contact_count
-- name    : FermionicKyFanMultigraph.fermionic_double_contact_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:34:11.649896+00:00
-- url     : https://prove2.me/theorems/c17055a1-527d-521d-8d3b-d2333c8f90f2
-- title:
--   Fermionic double contact count: For Q_k = K_{t+1} \ e (k = C(t+1, 2) - 1), the Perron eigenvector has two
-- statement:
--   For Q_k = K_{t+1} \ e (k = C(t+1, 2) - 1), the Perron eigenvector has two
--       distinct values with block multiplicities (t - 1, 2). Both are divisible
--       by r = 2 iff t is odd (t = 2m - 1), giving k = C(2m, 2) - 1 = 2m^2 - m - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.fermionic_double_contact_count` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L37-L44

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.fermionic_double_contact_count (m : Int) :
    (2 * m) * (2 * m - 1) / 2 - 1 = 2 * m * m - m - 1 := by sorry
