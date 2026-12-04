-- Prove2me | Theorems.hex_4f.hex_47.Thm_ClassNumberFormula_exists_formsQuotEquivClassGroup_neg
-- name    : ClassNumberFormula.exists_formsQuotEquivClassGroup_neg
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-30T14:52:22.953151+00:00
-- url     : https://prove2.me/theorems/4f47a4c9-1845-5e55-9b25-582b9640406a
-- title:
--   Form classes are equivalent to the class group (negative discriminant, model case)
-- statement:
--   For the model $K = \mathbb{Q}(\sqrt{m})$ with
--   $d = \mathrm{quadDisc}\, m < 0$, the quotient of the forms of discriminant
--   $d$ by proper equivalence is equivalent to the ideal class group of
--   $\mathcal{O}_K$: the two round trips (form–ideal–form and
--   ideal–form–ideal-up-to-class), well-definedness, and injectivity assemble
--   into an equivalence of types. No finiteness of the form side is needed in
--   advance — it follows from the equivalence.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem exists_formsQuotEquivClassGroup_neg (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] (hm : quadDisc m < 0) :
    Nonempty (Quot (fun f g : FormsOfDisc (quadDisc m) =>
      BinaryQuadForm.ProperlyEquivalent f.1 g.1) ≃ ClassGroup (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))) := by sorry

end ClassNumberFormula
