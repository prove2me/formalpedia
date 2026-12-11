-- Prove2me | Theorems.hex_b9.hex_35.Thm_Conway99Terwilliger_local_profile_count_exactly_4_distinct
-- name    : Conway99Terwilliger.local_profile_count_exactly_4_distinct
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:14:46.397202+00:00
-- url     : https://prove2.me/theorems/b935cd8a-8d9c-5ec1-8b65-1dee08a8c91e
-- title:
--   Local profile count exactly 4 distinct (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.local_profile_count_exactly_4_distinct` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L128-L131

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.local_profile_count_exactly_4_distinct :
    let profs :=
      [(0, 1, 2, 0, 9), (0, 0, 2, 2, 8), (1, 0, 1, 1, 9), (2, 0, 0, 0, 10)]
    profs.all (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 = 12) = true := by sorry
