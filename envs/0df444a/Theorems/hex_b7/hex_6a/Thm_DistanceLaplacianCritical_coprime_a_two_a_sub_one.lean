-- Prove2me | Theorems.hex_b7.hex_6a.Thm_DistanceLaplacianCritical_coprime_a_two_a_sub_one
-- name    : DistanceLaplacianCritical.coprime_a_two_a_sub_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:03:52.609347+00:00
-- url     : https://prove2.me/theorems/b76a3d87-de32-5a7a-b037-c79844439225
-- title:
--   Coprime a two a sub one: 5. Coprimality of Rook's graph transmission T with (2*a - 1):
-- statement:
--   5. Coprimality of Rook's graph transmission T with (2*a - 1):
--       Since T + a = b*(2*a - 1) and gcd(a, 2*a - 1) = 1, gcd(T, 2*a - 1) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianCritical.coprime_a_two_a_sub_one` from `src/lean/DistanceLaplacianCriticalCore.lean` (`ARR-2026-38HH7J07FN9QWB4V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Distance Laplacian Critical Groups: Arbitrary Irregular Graph Joins, Complete Multipartite Smith Normal Forms, and Exact d-Dimensional Hamming and Hyp", AIRR.SCIENCE record ARR-2026-38HH7J07FN9QWB4V, https://airr.science/papers/ARR-2026-38HH7J07FN9QWB4V/ â€” src/lean/DistanceLaplacianCriticalCore.lean#L94-L104

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem DistanceLaplacianCritical.coprime_a_two_a_sub_one (a : Nat) (ha : 1 ≤ a) :
    Nat.Coprime a (2 * a - 1) := by sorry
