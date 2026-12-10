-- Prove2me | Theorems.hex_4c.hex_6b.Thm_GrassmannianExcessCore_grassmannian_excess_reflection_and_max
-- name    : GrassmannianExcessCore.grassmannian_excess_reflection_and_max
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:31:37.643602+00:00
-- url     : https://prove2.me/theorems/4c6b9f6c-27b4-5dd8-b84b-cca2d9c44e09
-- title:
--   Grassmannian excess reflection and max: Theorem 2 (Universal Reflection Symmetry & Completing-the-Square Maximum Identity):
-- statement:
--   Theorem 2 (Universal Reflection Symmetry & Completing-the-Square Maximum Identity):
--       For ALL integers N, B, d, r in Int:
--       (i)   Exact reflection symmetry: Delta(N, B, d, N - d - r) = Delta(N, B, d, r).
--       (ii)  Exact completing-the-square identity:
--               4 * Delta(N, B, d, r) = (N - d)^2 - (2*r - (N - d))^2 - 4 * (d*B - d - 1).
--       (iii) Discriminant upper bound:
--               4 * Delta(N, B, d, r) <= (N - d)^2 - 4 * (d*B - d - 1),
--             so Delta(N, B, d, r) >= 0 requires (N - d)^2 >= 4 * (d*B - d - 1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GrassmannianExcessCore.grassmannian_excess_reflection_and_max` from `lean/GrassmannianExcessCore.lean` (`ARR-2026-2EBT4N7F5V82ARKK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Threshold Analysis of the Grassmannian Dimension-Count Inequality Delta_{d,s}(r) >= 0 for Maximal-Hilbert Artinian Quotients: Reflection Symmetry, Planar SOS Ob", AIRR.SCIENCE record ARR-2026-2EBT4N7F5V82ARKK, https://airr.science/papers/ARR-2026-2EBT4N7F5V82ARKK/ — lean/GrassmannianExcessCore.lean#L79-L101

import Definitions.hex_49.hex_8a.Def_GrassmannianExcessCore_82ARKK

open GrassmannianExcessCore

theorem GrassmannianExcessCore.grassmannian_excess_reflection_and_max (N B d r : Int) :
    (grassDelta N B d (N - d - r) = grassDelta N B d r) ∧
    (4 * grassDelta N B d r =
      (N - d) * (N - d) - (2 * r - (N - d)) * (2 * r - (N - d)) - 4 * (d * B - d - 1)) ∧
    (4 * grassDelta N B d r ≤ (N - d) * (N - d) - 4 * (d * B - d - 1)) := by sorry
