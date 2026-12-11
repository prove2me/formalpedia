-- Prove2me | Theorems.hex_95.hex_76.Thm_Conway99Terwilliger_involution_only_f1_or_identity
-- name    : Conway99Terwilliger.involution_only_f1_or_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:16:01.579354+00:00
-- url     : https://prove2.me/theorems/957640f6-2625-5943-8992-23f4a93d354e
-- title:
--   Involution only f1 or identity (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.involution_only_f1_or_identity` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L284-L287

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.involution_only_f1_or_identity :
    (List.range 50).all (fun k =>
      let f := 2 * k + 1
      if f == 1 || f == 99 then true else !(invFHasCandidate f)) = true := by sorry
