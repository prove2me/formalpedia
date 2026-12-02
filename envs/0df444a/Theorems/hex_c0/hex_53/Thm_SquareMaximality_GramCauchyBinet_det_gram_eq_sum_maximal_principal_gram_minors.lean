-- Prove2me | Theorems.hex_c0.hex_53.Thm_SquareMaximality_GramCauchyBinet_det_gram_eq_sum_maximal_principal_gram_minors
-- name    : SquareMaximality.GramCauchyBinet.det_gram_eq_sum_maximal_principal_gram_minors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:24.743924+00:00
-- url     : https://prove2.me/theorems/c0539b07-acdd-566e-baa6-3f5157021a0a
-- title:
--   Gram Cauchy Binet: det gram eq sum maximal principal gram minors
-- statement:
--   The determinant of a Gram matrix is the sum of the principal Gram
--   minors whose size is the number of rows of the original matrix.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L40-L67
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L40-L67

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]

theorem SquareMaximality.GramCauchyBinet.det_gram_eq_sum_maximal_principal_gram_minors
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) :
    Matrix.det (B * Bᵀ) =
      ∑ s ∈ Finset.univ.powersetCard (Fintype.card I),
        Matrix.det ((Bᵀ * B).submatrix
          (Subtype.val : s → E) (Subtype.val : s → E)) := by sorry
