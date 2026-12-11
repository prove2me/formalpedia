-- Prove2me | Theorems.hex_96.hex_a6.Thm_Conway99Terwilliger_subconstituent_triangles_split
-- name    : Conway99Terwilliger.subconstituent_triangles_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:14:02.907663+00:00
-- url     : https://prove2.me/theorems/96a654fb-d496-59aa-8265-30cf2136f7eb
-- title:
--   Subconstituent triangles split (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.subconstituent_triangles_split` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L89-L90

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.subconstituent_triangles_split :
    84 * 14 / 6 + 7 = 203 ∧ (231 - 7 - 84 : Nat) = 140 ∧ 840 / 6 = 140 := by sorry
