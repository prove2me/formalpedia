-- Prove2me | Theorems.hex_50.hex_3a.Thm_Airr_9SJV2G_CliffordOddLocaliser_clifford_general_s_capacity_bound
-- name    : Airr_9SJV2G.CliffordOddLocaliser.clifford_general_s_capacity_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:34:01.490001+00:00
-- url     : https://prove2.me/theorems/503ad413-692c-5df0-ad82-d0483f444ac7
-- title:
--   Clifford general s capacity bound: Conditional universal spinor-pair kernel-counting capacity bridge for odd dimension `d = 2r + 1`
-- statement:
--   Conditional universal spinor-pair kernel-counting capacity bridge for odd dimension `d = 2r + 1`
--       with spinor dimension `s = 2^r >= 2` (Theorem 5.1(b)):
--       given `np + nn + kd = s*n` and `kd + 2*s*nn >= s*n`, concludes `np - nn <= 2 * floor((s - 1) * n / 2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SJV2G.CliffordOddLocaliser.clifford_general_s_capacity_bound` from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L49-L84

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.clifford_general_s_capacity_bound (s n np nn kd : Nat)
    (hs : s ≥ 2)
    (htot : np + nn + kd = s * n)
    (hker : kd + 2 * s * nn ≥ s * n) :
    (np : Int) - (nn : Int) ≤ 2 * ((((s - 1) * n) / 2 : Nat) : Int) := by sorry
