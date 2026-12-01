-- Prove2me | Theorems.hex_7d.hex_80.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_comp
-- name    : ClassNumberFormula.BinaryQuadForm.ofIdealBasis_comp
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:05.95704+00:00
-- url     : https://prove2.me/theorems/7d80a8a2-4fa4-53f1-83d1-3917af3208e8
-- title:
--   Changing an ideal's basis by $SL_2(\mathbb{Z})$ properly equivalences its form
-- statement:
--   If two $\mathbb{Z}$-bases of the same ideal are related by the column
--   action of a matrix $\gamma \in SL_2(\mathbb{Z})$, the forms they define are
--   properly equivalent: the norm form of the new basis is the substitution of the
--   old norm form by $\gamma$ (up to the inverse/transpose bookkeeping that
--   proper equivalence absorbs). This is the well-definedness of the form of an
--   ideal, at the level of a single ideal.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.ofIdealBasis_comp (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (e e' : Module.Basis (Fin 2) ℤ I)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : ∀ i, (e' i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = ∑ j, ((γ : Matrix (Fin 2) (Fin 2) ℤ) j i) • (e j : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) :
    BinaryQuadForm.ProperlyEquivalent (BinaryQuadForm.ofIdealBasis m e')
      (BinaryQuadForm.ofIdealBasis m e) := by sorry

end ClassNumberFormula
