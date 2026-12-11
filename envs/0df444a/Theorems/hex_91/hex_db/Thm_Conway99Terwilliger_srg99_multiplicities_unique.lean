-- Prove2me | Theorems.hex_91.hex_db.Thm_Conway99Terwilliger_srg99_multiplicities_unique
-- name    : Conway99Terwilliger.srg99_multiplicities_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:16:43.206128+00:00
-- url     : https://prove2.me/theorems/91db3bdf-ae96-5b08-84d4-706f9c65aef5
-- title:
--   Srg99 multiplicities unique (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.srg99_multiplicities_unique` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L43-L51

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.srg99_multiplicities_unique (f3 f4 : Nat)
    (hsum : 1 + f3 + f4 = 99)
    (htr : 14 + 3 * f3 = 4 * f4) :
    f3 = 54 ∧ f4 = 44 := by sorry
