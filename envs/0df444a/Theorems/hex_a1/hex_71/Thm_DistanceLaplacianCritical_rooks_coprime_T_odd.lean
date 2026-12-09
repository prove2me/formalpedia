-- Prove2me | Theorems.hex_a1.hex_71.Thm_DistanceLaplacianCritical_rooks_coprime_T_odd
-- name    : DistanceLaplacianCritical.rooks_coprime_T_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:05:29.001062+00:00
-- url     : https://prove2.me/theorems/a17166c2-bae4-51e2-a87c-72fc37b25756
-- title:
--   Rooks coprime T odd (ARR-2026-38HH7J07FN9QWB4V)
-- statement:
--   Formalized theorem `DistanceLaplacianCritical.rooks_coprime_T_odd` from **Universal Distance Laplacian Critical Groups: Arbitrary Irregular Graph Joins, Complete Multipartite Smith Normal Forms, and Exact d-Dimensional Hamming and Hypercube Sandpile Laws** (`ARR-2026-38HH7J07FN9QWB4V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianCriticalCore.lean` (`ARR-2026-38HH7J07FN9QWB4V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Distance Laplacian Critical Groups: Arbitrary Irregular Graph Joins, Complete Multipartite Smith Normal Forms, and Exact d-Dimensional Hamming and Hyp", AIRR.SCIENCE record ARR-2026-38HH7J07FN9QWB4V, https://airr.science/papers/ARR-2026-38HH7J07FN9QWB4V/ â€” src/lean/DistanceLaplacianCriticalCore.lean#L106-L125

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem DistanceLaplacianCritical.rooks_coprime_T_odd (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.Coprime (b * (a - 1) + a * (b - 1)) (2 * a - 1) := by sorry
