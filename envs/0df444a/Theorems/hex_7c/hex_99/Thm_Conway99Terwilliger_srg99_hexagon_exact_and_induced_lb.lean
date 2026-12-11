-- Prove2me | Theorems.hex_7c.hex_99.Thm_Conway99Terwilliger_srg99_hexagon_exact_and_induced_lb
-- name    : Conway99Terwilliger.srg99_hexagon_exact_and_induced_lb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:15:18.123974+00:00
-- url     : https://prove2.me/theorems/7c998384-0565-5d91-8b50-693109485e50
-- title:
--   Srg99 hexagon exact and induced lb (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.srg99_hexagon_exact_and_induced_lb` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L182-L203

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.srg99_hexagon_exact_and_induced_lb :
    let tr6 : Nat := 14^6 + 54 * 3^6 + 44 * 4^6
    let n : Nat := 99
    let k : Nat := 14
    let t : Nat := 231
    let c4 : Nat := 2079
    let e : Nat := 693
    let w2 : Nat := n * k
    let p3 : Nat := n * k * (k - 1) / 2 - 3 * t
    let w3 : Nat := 12 * p3 + 60 * t
    let claw : Nat := n * (k * (k - 2) * (k - 4) / 6)
    let k3p : Nat := 3 * t * (k - 2)
    let p4 : Nat := e * (k - 2)^2 - 4 * c4
    let bow : Nat := n * (k / 2) * (k / 2 - 1) / 2
    let c4p : Nat := 4 * c4 * (k - 2)
    let rem : Nat := tr6 - (w2 + w3 + 12 * claw + 6 * p4 + 24 * k3p + 72 * c4 + 12 * c4p + 24 * bow)
    tr6 = 7749126 ∧
    rem % 12 = 0 ∧
    rem / 12 = 429660 ∧
    693 * (12 * 11 / 2) = 45738 ∧
    5 * 41580 - 2 * 8316 = 191268 ∧
    429660 - (45738 + 191268) = 192654 := by sorry
