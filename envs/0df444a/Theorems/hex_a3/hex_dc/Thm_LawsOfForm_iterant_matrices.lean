-- Prove2me | Theorems.hex_a3.hex_dc.Thm_LawsOfForm_iterant_matrices
-- name    : LawsOfForm.iterant_matrices
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:27.49403+00:00
-- url     : https://prove2.me/theorems/a3dc662c-693f-53d6-a398-47d1a93c359b
-- title:
--   Kauffman's iterants — 2 by 2 matrices as A + Bη
-- statement:
--   Write the matrix with rows (a, b) and (c, d) as A + Bη with A = [a, d] and B = [b, c], and multiply by ηη = 1 and ηQ = D(Q)η. Then the product of iterant forms is the product of matrices, the determinant is ad - bc, and i = εη is the matrix with rows (0, -1) and (1, 0), whose square is -1.
-- source:
--   L. H. Kauffman, 'Space and Time in Computation and Discrete Physics' (2010), section 8.

import Definitions.hex_c9.hex_53.Def_LawsOfForm_Iterants

set_option autoImplicit false

namespace LawsOfForm
theorem iterant_matrices {R : Type} [CommRing R] :
    (∀ P Q : (R × R) × (R × R),
      iterantMatrix (iterantMul P Q).1 (iterantMul P Q).2 = iterantMatrix P.1 P.2 * iterantMatrix Q.1 Q.2) ∧
    (∀ A B : R × R, (iterantMatrix A B).det = A.1 * A.2 - B.1 * B.2) ∧
    iterantMatrix (0 : R × R) (polarity R) = !![0, -1; 1, 0] ∧
    iterantMatrix (0 : R × R) (polarity R) * iterantMatrix (0 : R × R) (polarity R) = -1 := by sorry
end LawsOfForm
