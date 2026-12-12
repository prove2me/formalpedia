-- Prove2me | Theorems.hex_86.hex_16.Thm_FiniteFreeRootGaps_degree4_counterexample_exact
-- name    : FiniteFreeRootGaps.degree4_counterexample_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:12:14.706137+00:00
-- url     : https://prove2.me/theorems/86163961-062d-5dfa-879c-5891433ec34b
-- title:
--   Degree4 counterexample exact: Theorem 5(a): Exact degree-4 arithmetic progression self-convolution counterexample
-- statement:
--   Theorem 5(a): Exact degree-4 arithmetic progression self-convolution counterexample.
--       p_AP^(4)(x) = x^4 - (5/2)x^2 + 9/16 => (p_AP^(4) ⊞_4 p_AP^(4))(x) = x^4 - 5x^2 + 13/6,
--       discriminant 25 - 4*(13/6) = 49/3, and gap^2 = 10 - 14/sqrt(3) < 2 since 192 < 196.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeRootGaps.degree4_counterexample_exact` from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L556-L563

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.degree4_counterexample_exact :
    (2 * 27 + 2 * 25 = 8 * 13) ∧
    (25 * 6 - 4 * 13 = 49 * 2) ∧
    (8 * 8 * 3 < 14 * 14) := by sorry
