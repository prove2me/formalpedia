-- Prove2me | Theorems.hex_7e.hex_c2.Thm_Conway99Terwilliger_local_profile_d5_range
-- name    : Conway99Terwilliger.local_profile_d5_range
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:14:40.407106+00:00
-- url     : https://prove2.me/theorems/7ec2246a-22aa-50cd-b403-a226342d206e
-- title:
--   Local profile d5 range (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.local_profile_d5_range` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L119-L126

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.local_profile_d5_range :
    (List.range 2).all (fun d1a =>
      (List.range 2).all (fun d1b =>
        (List.range 2).all (fun d2 =>
          if localProfileValid d1a d1b d2 then
            let d5 := 8 + d1a + d1b + d2
            (8 <= d5) && (d5 <= 10)
          else true))) = true := by sorry
