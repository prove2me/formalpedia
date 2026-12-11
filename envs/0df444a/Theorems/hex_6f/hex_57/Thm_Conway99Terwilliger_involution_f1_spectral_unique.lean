-- Prove2me | Theorems.hex_6f.hex_57.Thm_Conway99Terwilliger_involution_f1_spectral_unique
-- name    : Conway99Terwilliger.involution_f1_spectral_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:16:07.611006+00:00
-- url     : https://prove2.me/theorems/6f57cb02-726a-54d7-8373-12d97bb820b6
-- title:
--   Involution f1 spectral unique (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.involution_f1_spectral_unique` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L289-L293

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.involution_f1_spectral_unique :
    invSpecTwoEFlipList 1 = [98, 84, 70, 56, 42, 28, 14, 0] ∧
    2 * 1 * invP1 1 0 = 14 ∧
    (99 - 1 : Nat) / 2 = 49 ∧
    2 * (4 * 22 - 3 * 27 : Int) = 14 := by sorry
