-- Prove2me | Theorems.hex_58.hex_fe.Thm_SquareMaximality_GramCauchyBinet_det_principal_gram_eq_sq_minor
-- name    : SquareMaximality.GramCauchyBinet.det_principal_gram_eq_sq_minor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:25.113448+00:00
-- url     : https://prove2.me/theorems/58fe0cf4-f1da-58d2-b036-b66fb516cfae
-- title:
--   Gram Cauchy Binet: det principal gram eq sq minor
-- statement:
--   A principal Gram minor is the square of any corresponding maximal
--   minor.  The equivalence merely chooses an ordering of the selected columns.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L71-L85
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L71-L85

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]

theorem SquareMaximality.GramCauchyBinet.det_principal_gram_eq_sq_minor
    [Fintype I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) (s : Finset E) (e : ↑s ≃ I) :
    Matrix.det ((Bᵀ * B).submatrix
      (Subtype.val : s → E) (Subtype.val : s → E)) =
      Matrix.det (B.submatrix e Subtype.val) ^ 2 := by sorry
