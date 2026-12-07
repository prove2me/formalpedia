-- Prove2me | Theorems.hex_76.hex_83.Thm_P07B_AffineProductCriterion
-- name    : P07B_AffineProductCriterion
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T17:04:03.496319+00:00
-- url     : https://prove2.me/theorems/76838a7f-0502-597a-a125-f266b02f0afc
-- title:
--   Product of two F₂ affine functions is affine exactly for dependent linear parts
-- statement:
--   For every finite dimension n, including n = 0, and every pair of affine functions from F₂ⁿ to F₂ (with arbitrary constant terms), their pointwise product is affine if and only if their linear parts are linearly dependent over F₂. In this field, that means one linear part is zero or the two linear parts are equal. This is only the algebraic affine-product subtheorem; it does not claim a Frege simulation or any proof-length bound.
-- source:
--   Affine-gate criterion appearing in the restricted P07-B research analysis; this theorem concerns only finite-dimensional affine functions over F2.

import Definitions.hex_ac.hex_02.Def_P07B_AffineProductIsAffine

theorem P07B_AffineProductCriterion {n : ℕ} (f g : P07B.AffineForm n) : P07B.IsAffine (fun x => P07B.affineEval f x * P07B.affineEval g x) ↔ P07B.LinearPartsRelated f.linear g.linear := by sorry
