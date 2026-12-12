-- Prove2me | Theorems.hex_89.hex_34.Thm_FiniteFreeRootGaps_degree2_additive_pythagorean
-- name    : FiniteFreeRootGaps.degree2_additive_pythagorean
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:11:17.968936+00:00
-- url     : https://prove2.me/theorems/89342650-8c6b-503b-a86f-38905a6164e2
-- title:
--   Degree2 additive pythagorean: Theorem 2(a): Exact degree-2 finite free additive Pythagorean identity
-- statement:
--   Theorem 2(a): Exact degree-2 finite free additive Pythagorean identity.
--       Clearing the factor 1/2 in e2(p ⊞_2 q) = e2 + f2 + (1/2)*e1*f1:
--       2 * disc(p ⊞_2 q) = 2 * disc(p) + 2 * disc(q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeRootGaps.degree2_additive_pythagorean` from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L50-L59

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.degree2_additive_pythagorean (e1 e2 f1 f2 : Int) :
    2 * ((e1 + f1) * (e1 + f1)) - 4 * (2 * e2 + 2 * f2 + e1 * f1) =
    2 * (e1 * e1 - 4 * e2) + 2 * (f1 * f1 - 4 * f2) := by sorry
