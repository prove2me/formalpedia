-- Prove2me | Theorems.hex_60.hex_bf.Thm_FiniteFreeRootGaps_dyson_rate_lower_bound_even
-- name    : FiniteFreeRootGaps.dyson_rate_lower_bound_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:13:07.886675+00:00
-- url     : https://prove2.me/theorems/60bf6bce-7bba-5bfc-94cf-6eaba1403cc3
-- title:
--   Dyson rate lower bound even: Theorem 4(b): Even-parity optimal Dyson expansion bound:
-- statement:
--   Theorem 4(b): Even-parity optimal Dyson expansion bound:
--       1/(L+1) + 1/(R+1) >= 4 / (L + R + 2), cleared of denominators:
--       4 * (L + 1) * (R + 1) <= (L + R + 2)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeRootGaps.dyson_rate_lower_bound_even` from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L505-L520

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.dyson_rate_lower_bound_even (L R : Nat) :
    4 * ((L + 1) * (R + 1)) ≤ (L + R + 2) * (L + R + 2) := by sorry
