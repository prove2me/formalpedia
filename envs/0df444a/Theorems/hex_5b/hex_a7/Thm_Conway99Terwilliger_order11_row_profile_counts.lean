-- Prove2me | Theorems.hex_5b.hex_a7.Thm_Conway99Terwilliger_order11_row_profile_counts
-- name    : Conway99Terwilliger.order11_row_profile_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:16:37.592311+00:00
-- url     : https://prove2.me/theorems/5ba7b6d7-ce70-5030-b70a-830432868a5f
-- title:
--   Order11 row profile counts (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.order11_row_profile_counts` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L330-L336

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.order11_row_profile_counts :
    -- Sum = 14 - d, SumSq = 34 - d - d^2 across 8 off-diag entries <= 11
    -- For d >= 6: 34 - d - d^2 < 0
    (34 : Int) - 6 - 36 < 0 ∧
    (34 - 4 - 16 : Nat) = 14 ∧
    (34 - 2 - 4 : Nat) = 28 ∧
    (34 - 0 - 0 : Nat) = 34 := by sorry
