-- Prove2me | Theorems.hex_b4.hex_85.Thm_FiniteFreeRootGaps_discriminant_dominates_deformed
-- name    : FiniteFreeRootGaps.discriminant_dominates_deformed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:13:02.039032+00:00
-- url     : https://prove2.me/theorems/b485385e-0258-5fa6-9f12-0404a3068b0c
-- title:
--   Discriminant dominates deformed: Theorem 3(b) Part 4: Real-rootedness domination (U = 3u >= mu, V = 3v >= mu, mu >= 3)
-- statement:
--   Theorem 3(b) Part 4: Real-rootedness domination (U = 3u >= mu, V = 3v >= mu, mu >= 3).
--       Delta(U/3, V/3) - D_mu(U/3, V/3) >= (mu - 3)^3 * (mu + 1) >= 0.
--       Hence D_mu >= 0 and mu > 3 strictly implies Delta > 0 (3 distinct positive real roots).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeRootGaps.discriminant_dominates_deformed` from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L347-L456

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.discriminant_dominates_deformed (mu U V : Int)
    (hmu : 3 ≤ mu) (hU : mu ≤ U) (hV : mu ≤ V) :
    let Delta := (U * U) * (V * V) + 18 * (U * V) - 4 * (U * U * U + V * V * V) - 27
    let Dmu   := (U * U) * (V * V) + mu * (mu + 3) * (U * V) - (mu + 1) * (U * U * U + V * V * V) - mu * mu * mu
    (mu - 3) * (mu - 3) * (mu - 3) * (mu + 1) ≤ Delta - Dmu := by sorry
