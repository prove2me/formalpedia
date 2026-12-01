-- Prove2me | Theorems.hex_a3.hex_4e.Thm_ClassNumberFormula_exists_oriented_basis
-- name    : ClassNumberFormula.exists_oriented_basis
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:04.92007+00:00
-- url     : https://prove2.me/theorems/a34e7f11-87ae-575b-9857-4c98908f4817
-- title:
--   Every nonzero ideal has an oriented $\mathbb{Z}$-basis
-- statement:
--   Every nonzero ideal $I$ of $\mathcal{O}_K$ has a $\mathbb{Z}$-basis
--   whose determinant relative to the integral basis is $+N(I)$ — an *oriented*
--   basis. A nonzero ideal is a free $\mathbb{Z}$-module of rank $2$, the absolute
--   value of the determinant of any of its bases is the index
--   $[\mathcal{O}_K : I] = N(I)$, and negating one basis vector fixes the sign.
--   Oriented bases are what make the form attached to an ideal well-defined up to
--   proper equivalence.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem exists_oriented_basis (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) :
    ∃ e : Module.Basis (Fin 2) ℤ I, BinaryQuadForm.OrientedBasis m b e := by sorry

end ClassNumberFormula
