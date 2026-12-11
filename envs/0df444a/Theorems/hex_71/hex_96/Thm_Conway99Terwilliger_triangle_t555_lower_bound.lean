-- Prove2me | Theorems.hex_71.hex_96.Thm_Conway99Terwilliger_triangle_t555_lower_bound
-- name    : Conway99Terwilliger.triangle_t555_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:14:58.089474+00:00
-- url     : https://prove2.me/theorems/7196f2cb-a49e-5ce6-9bab-d8208c2b8738
-- title:
--   Triangle t555 lower bound (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.triangle_t555_lower_bound` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L137-L164

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.triangle_t555_lower_bound
    (T255 T444 T445 T455 T555 E1 E2 E4 : Nat)
    (h_tot : T255 + T444 + T445 + T455 + T555 = 140)
    (h_255 : T255 = E2)
    (h_e4  : 3 * T444 + 2 * T445 + T455 = E4)
    (h_sum : E4 + E1 + 2 * E2 = 84) :
    T555 = 56 + E1 + T255 + 2 * T444 + T445 ∧ T555 ≥ 56 + E1 + E2 := by sorry
