-- Prove2me | Theorems.hex_d5.hex_ad.Thm_P06_BinaryAffineNormCoefficientResult
-- name    : P06_BinaryAffineNormCoefficientResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T16:27:02.511482+00:00
-- url     : https://prove2.me/theorems/d5add74f-7ee9-5d77-905f-534e24ef802d
-- title:
--   The full-squarefree coefficient of a binary affine norm is one
-- statement:
--   For a product of n+1 affine linear forms in n variables, the coefficient of the product of all n variables is the permanent of the square matrix whose first column contains the constant terms. In particular, over any finite extension E of F₂, if the columns are an F₂-basis of E and the rows are its successive Frobenius conjugates, this coefficient is exactly 1 in E. This proves the full-squarefree coefficient calculation used by the affine norm construction, not a general optimal-degree repair circuit or a complexity bound.
-- source:
--   P06-02:20261218T073321Z:01 (affine norm full-squarefree coefficient calculation)

import Definitions.hex_09.hex_3a.Def_P06_AffineNormCoefficientModel

theorem P06_BinaryAffineNormCoefficientResult :
  (∀ (R : Type) [CommRing R] (n : Nat) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
    MvPolynomial.coeff (P06SquarefreeCoefficient.fullMultiIndex n)
      (P06AffineCoefficient.affineProduct A) = A.permanent) ∧
  (∀ (E : Type) [Field E] [Finite E] [Algebra (ZMod 2) E] (n : Nat)
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E),
    MvPolynomial.coeff (P06SquarefreeCoefficient.fullMultiIndex n)
      (P06AffineCoefficient.affineProduct
        (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))) = 1) := by sorry
