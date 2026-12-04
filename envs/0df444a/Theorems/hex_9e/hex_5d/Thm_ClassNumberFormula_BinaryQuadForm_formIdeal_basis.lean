-- Prove2me | Theorems.hex_9e.hex_5d.Thm_ClassNumberFormula_BinaryQuadForm_formIdeal_basis
-- name    : ClassNumberFormula.BinaryQuadForm.formIdeal_basis
-- status  : Disproved
-- author  : @pageman
-- created : 2026-11-30T14:51:45.022609+00:00
-- url     : https://prove2.me/theorems/9e5d7587-04aa-5685-b717-dd10f25190ab
-- title:
--   $(a, \beta)$ is a $\mathbb{Z}$-basis of the ideal of a form
-- statement:
--   The ideal $I(f) = a\mathbb{Z} + \beta\mathbb{Z}$ of a form
--   $f = \langle a, b, c\rangle$ of discriminant $\mathrm{quadDisc}\, m$ has
--   $(a, \beta)$ as a $\mathbb{Z}$-basis: the span is closed under multiplication
--   by $\mathcal{O}_K$ because the multiplication table of the model expresses
--   $\omega a$ and $\omega\beta$ as integral combinations of $a$ and $\beta$,
--   and the pair is linearly independent since it is triangular relative to the
--   integral basis. This basis is the bridge between the form side and the ideal
--   side of the correspondence.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.formIdeal_basis (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) :
    ∃ e : Module.Basis (Fin 2) ℤ (f.formIdeal m hf),
      ((e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (f.a : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) ∧ ((e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = f.beta m := by sorry

end ClassNumberFormula
