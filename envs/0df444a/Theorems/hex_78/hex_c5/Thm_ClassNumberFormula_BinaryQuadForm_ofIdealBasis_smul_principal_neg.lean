-- Prove2me | Theorems.hex_78.hex_c5.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_smul_principal_neg
-- name    : ClassNumberFormula.BinaryQuadForm.ofIdealBasis_smul_principal_neg
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:05.943898+00:00
-- url     : https://prove2.me/theorems/78c58799-4710-538f-92eb-0e53514fa29f
-- title:
--   Principal scaling does not change an ideal's form (negative discriminant)
-- statement:
--   On the negative-discriminant track, scaling an ideal by a principal
--   ideal $(x)$ does not change its form: every norm is multiplied by $N(x)$ and
--   the ideal norm by $|N(x)|$, and $N(x) > 0$ in the imaginary case, so the
--   quotients defining the form are unchanged. This is the well-definedness of
--   the form of an ideal *class*.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.ofIdealBasis_smul_principal_neg (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hm : quadDisc m < 0)
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I)
    (x : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) (hx : x ≠ 0)
    (e' : Module.Basis (Fin 2) ℤ (Ideal.span {x} * I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))))
    (he' : ∀ i, (e' i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) = x * (e i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) :
    BinaryQuadForm.ofIdealBasis m e' = BinaryQuadForm.ofIdealBasis m e := by sorry

end ClassNumberFormula
