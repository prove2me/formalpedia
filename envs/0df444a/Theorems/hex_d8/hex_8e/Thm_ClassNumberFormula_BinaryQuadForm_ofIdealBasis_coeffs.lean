-- Prove2me | Theorems.hex_d8.hex_8e.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_coeffs
-- name    : ClassNumberFormula.BinaryQuadForm.ofIdealBasis_coeffs
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:06.396056+00:00
-- url     : https://prove2.me/theorems/d88e824e-d3a3-5e51-8c33-6205c9f3c767
-- title:
--   The coefficients of the form of an ideal basis are honest integers
-- statement:
--   For a $\mathbb{Z}$-basis $e$ of an ideal $I$, the ideal norm $N(I)$
--   divides the norms of the basis vectors and their sum — since $N(I)$ divides
--   the norm of every element of $I$. These are exactly the divisibilities that
--   make the three coefficients of the form of an ideal basis integers rather
--   than formal integer divisions.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.ofIdealBasis_coeffs (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (e : Module.Basis (Fin 2) ℤ I) :
    (I.absNorm : ℤ) ∣ Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) ∧
    (I.absNorm : ℤ) ∣ Algebra.norm ℤ ((e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
        - Algebra.norm ℤ (e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) - Algebra.norm ℤ (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) ∧
    (I.absNorm : ℤ) ∣ Algebra.norm ℤ (e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) := by sorry

end ClassNumberFormula
