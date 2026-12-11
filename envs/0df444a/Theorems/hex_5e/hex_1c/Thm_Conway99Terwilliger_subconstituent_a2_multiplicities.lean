-- Prove2me | Theorems.hex_5e.hex_1c.Thm_Conway99Terwilliger_subconstituent_a2_multiplicities
-- name    : Conway99Terwilliger.subconstituent_a2_multiplicities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:16:49.026908+00:00
-- url     : https://prove2.me/theorems/5e1c3813-f84f-53f3-921e-d59b4042bd12
-- title:
--   Subconstituent a2 multiplicities (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.subconstituent_a2_multiplicities` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L71-L78

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.subconstituent_a2_multiplicities (m3 m4 : Nat)
    (hdim : m3 + m4 = 70)
    (htr : 12 + 3 * m3 = 2 * 6 + 4 * m4) :
    m3 = 40 ∧ m4 = 30 := by sorry
