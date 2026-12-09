-- Prove2me | Theorems.hex_cd.hex_3c.Thm_DistanceLaplacianCritical_rooks_transmission_factor_a
-- name    : DistanceLaplacianCritical.rooks_transmission_factor_a
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:05:22.947472+00:00
-- url     : https://prove2.me/theorems/cd3cad04-daed-506e-85a3-b59dab8baa7a
-- title:
--   Rooks transmission factor a (ARR-2026-38HH7J07FN9QWB4V)
-- statement:
--   Formalized theorem `DistanceLaplacianCritical.rooks_transmission_factor_a` from **Universal Distance Laplacian Critical Groups: Arbitrary Irregular Graph Joins, Complete Multipartite Smith Normal Forms, and Exact d-Dimensional Hamming and Hypercube Sandpile Laws** (`ARR-2026-38HH7J07FN9QWB4V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianCriticalCore.lean` (`ARR-2026-38HH7J07FN9QWB4V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Distance Laplacian Critical Groups: Arbitrary Irregular Graph Joins, Complete Multipartite Smith Normal Forms, and Exact d-Dimensional Hamming and Hyp", AIRR.SCIENCE record ARR-2026-38HH7J07FN9QWB4V, https://airr.science/papers/ARR-2026-38HH7J07FN9QWB4V/ â€” src/lean/DistanceLaplacianCriticalCore.lean#L88-L92

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem DistanceLaplacianCritical.rooks_transmission_factor_a (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (b * (a - 1) + a * (b - 1)) + a = b * (2 * a - 1) := by sorry
