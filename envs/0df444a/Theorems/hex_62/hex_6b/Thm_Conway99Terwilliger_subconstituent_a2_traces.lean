-- Prove2me | Theorems.hex_62.hex_6b.Thm_Conway99Terwilliger_subconstituent_a2_traces
-- name    : Conway99Terwilliger.subconstituent_a2_traces
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:13:53.937573+00:00
-- url     : https://prove2.me/theorems/626bd116-74bd-5dd5-b983-8d89b079ea1a
-- title:
--   Subconstituent a2 traces (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.subconstituent_a2_traces` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L80-L87

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.subconstituent_a2_traces :
    (12 : Int)^1 + 6 * (-2)^1 + 40 * 3^1 + 30 * (-4)^1 = 0 ∧
    (12 : Int)^2 + 6 * (-2)^2 + 40 * 3^2 + 30 * (-4)^2 = 1008 ∧
    (12 : Int)^3 + 6 * (-2)^3 + 40 * 3^3 + 30 * (-4)^3 = 840 ∧
    (12 : Int)^4 + 6 * (-2)^4 + 40 * 3^4 + 30 * (-4)^4 = 31752 ∧
    (12 : Int)^5 + 6 * (-2)^5 + 40 * 3^5 + 30 * (-4)^5 = 227640 ∧
    (12 : Int)^6 + 6 * (-2)^6 + 40 * 3^6 + 30 * (-4)^6 = 3138408 ∧
    (12 : Int)^7 + 6 * (-2)^7 + 40 * 3^7 + 30 * (-4)^7 = 35427000 := by sorry
