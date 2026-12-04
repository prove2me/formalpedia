-- Prove2me | Theorems.hex_bd.hex_c1.Thm_ClassNumberFormula_BinaryQuadForm_discr_ofIdealBasis
-- name    : ClassNumberFormula.BinaryQuadForm.discr_ofIdealBasis
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-30T14:53:34.851032+00:00
-- url     : https://prove2.me/theorems/bdc109d8-035c-5aad-a636-9ddff76443fc
-- title:
--   The discriminant of an ideal basis, via the integral basis
-- statement:
--   For the model field K = ℚ(√m) with ring of integers O_K, an integral basis b of O_K and a ℤ-basis e of a nonzero ideal I, the discriminant of e (as a family in K) is the square of the determinant of the coordinate matrix of e relative to b, times the field discriminant quadDisc m.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.discr_ofIdealBasis (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (e : Module.Basis (Fin 2) ℤ I) :
    Algebra.discr ℚ (fun i => ((e i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) =
      (Matrix.det (fun i j => ((b.repr (e j) i : ℤ) : ℚ))) ^ 2 * (quadDisc m : ℚ) := by sorry

end ClassNumberFormula
