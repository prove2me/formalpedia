-- Prove2me | Theorems.hex_cd.hex_e7.Thm_Conway99Terwilliger_involution_odd_even_ker_multiplicities
-- name    : Conway99Terwilliger.involution_odd_even_ker_multiplicities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:16:54.787827+00:00
-- url     : https://prove2.me/theorems/cde72fbc-c4cb-537d-96c6-6abe549daf3c
-- title:
--   Involution odd even ker multiplicities (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.involution_odd_even_ker_multiplicities` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L295-L299

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.involution_odd_even_ker_multiplicities (m3 m4 : Nat)
    (hdim : m3 + m4 = 35)
    (htr : 3 * m3 = 4 * m4) :
    m3 = 20 ∧ m4 = 15 := by sorry
