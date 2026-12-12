-- Prove2me | Theorems.hex_72.hex_db.Thm_Airr_9SJV2G_CliffordOddLocaliser_weyl_odd_localiser_inertia_bound
-- name    : Airr_9SJV2G.CliffordOddLocaliser.weyl_odd_localiser_inertia_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:34:44.22706+00:00
-- url     : https://prove2.me/theorems/72dba17d-1773-5e02-9494-87f8e13efebb
-- title:
--   Weyl odd localiser inertia bound: Conditional integer Weyl inertia bridge for `L(X, W)`:
-- statement:
--   Conditional integer Weyl inertia bridge for `L(X, W)`:
--       given `p + q = n`, `nnS <= n`, and Weyl's lower bound `n - nnS >= p - q`,
--       concludes `sig(X) - sig(S) <= 2 * min(p, q)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.weyl_odd_localiser_inertia_bound` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L121-L129

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.weyl_odd_localiser_inertia_bound (p q n nnS : Nat)
    (hpq : p + q = n)
    (hnn : nnS ≤ n)
    (hweyl : (n : Int) - (nnS : Int) ≥ (p : Int) - (q : Int)) :
    (p : Int) - (q : Int) - (((n : Int) - (nnS : Int)) - (nnS : Int)) ≤ 2 * (min p q : Int) := by sorry
