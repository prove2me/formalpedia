-- Prove2me | Theorems.hex_8d.hex_c2.Thm_Conway99Terwilliger_srg99_pentagon_exact
-- name    : Conway99Terwilliger.srg99_pentagon_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:15:10.348283+00:00
-- url     : https://prove2.me/theorems/8dc2b276-f162-5611-9f9a-416bda604dfa
-- title:
--   Srg99 pentagon exact (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.srg99_pentagon_exact` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L172-L180

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.srg99_pentagon_exact :
    let tr5 : Nat := 14^5 + 54 * 3^5 - 44 * 4^5
    let w3 : Nat := 30 * 231
    let w4 : Nat := 30 * 231 * 12
    tr5 = 505890 ∧
    (tr5 - w3 - w4) / 10 = 41580 ∧
    (tr5 - w3 - w4) % 10 = 0 ∧
    693 * 12 = 8316 ∧
    41580 - 8316 = 33264 := by sorry
