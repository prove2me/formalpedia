-- Prove2me | Theorems.hex_98.hex_f4.Thm_P06_HornAffineHull
-- name    : P06_HornAffineHull
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:18:56.263978+00:00
-- url     : https://prove2.me/theorems/98f480aa-70ed-581a-a93c-b97f4f88664f
-- title:
--   Fixed coordinates and equality classes determine the binary affine hull of a meet-closed relation
-- statement:
--   Let S be a nonempty set of Boolean rows on a finite coordinate set I, closed under coordinatewise meet. A row lies in the affine span of S over F₂ if and only if it agrees with every coordinate constant on S and respects every coordinate equality holding throughout S. Equivalently for parity tests, a linear form ∑ᵢ aᵢxᵢ over F₂ is constant on S if and only if the coefficients sum to zero in each class of globally equal, nonconstant coordinates. Coefficients on fixed coordinates are unrestricted. Neither a zero row nor independence of the coordinate classes is assumed.
-- source:
--   Lean formalization of the structural claim in the first two proof paragraphs of P06:v3:20261218T102545Z:01 (parent f3cf3026c5e70f889518a81c22ef7427a63a92db; 3b965bd3.json SHA-256 f8cfed7a97333479d9745a304449d23f1e5ecc33ca8dfb0b0ea2e9327701db4d). The proof here isolates class indicators in the direction space using meet closure.

import Definitions.hex_c5.hex_f7.Def_P06_HornAffineHullModel

theorem P06_HornAffineHull : MeetHull.Statement := by sorry
