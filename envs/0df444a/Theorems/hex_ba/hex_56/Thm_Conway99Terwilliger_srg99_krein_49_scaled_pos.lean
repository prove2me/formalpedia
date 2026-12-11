-- Prove2me | Theorems.hex_ba.hex_56.Thm_Conway99Terwilliger_srg99_krein_49_scaled_pos
-- name    : Conway99Terwilliger.srg99_krein_49_scaled_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:13:38.751555+00:00
-- url     : https://prove2.me/theorems/ba565c65-2c9c-51d5-8148-d889d4cfb27f
-- title:
--   Srg99 krein 49 scaled pos (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.srg99_krein_49_scaled_pos` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L56-L64

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.srg99_krein_49_scaled_pos :
    (1629 : Nat) > 0 ∧ (1188 : Nat) > 0 ∧ (968 : Nat) > 0 ∧
    (1458 : Nat) > 0 ∧ (649 : Nat) > 0 ∧
    (49 + 1629 + 968 : Nat) = 49 * 54 ∧
    (1188 + 1458 : Nat) = 49 * 54 ∧
    (968 + 1188 : Nat) = 49 * 44 ∧
    (49 + 1458 + 649 : Nat) = 49 * 44 ∧
    (44 * 1188 : Nat) = 54 * 968 ∧
    (44 * 1458 : Nat) = 54 * 1188 := by sorry
