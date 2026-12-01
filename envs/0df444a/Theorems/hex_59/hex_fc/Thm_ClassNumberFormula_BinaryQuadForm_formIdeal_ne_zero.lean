-- Prove2me | Theorems.hex_59.hex_fc.Thm_ClassNumberFormula_BinaryQuadForm_formIdeal_ne_zero
-- name    : ClassNumberFormula.BinaryQuadForm.formIdeal_ne_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:45.774521+00:00
-- url     : https://prove2.me/theorems/59fc3d62-c06d-585f-bcaf-845f97b6f638
-- title:
--   The ideal of a form with $a \neq 0$ is nonzero
-- statement:
--   If the leading coefficient of a form is nonzero, its ideal is a nonzero
--   ideal: its norm is $|a| \neq 0$. This is what allows the ideal of a form to
--   define a class in the ideal class group.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.formIdeal_ne_zero (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (ha : f.a ≠ 0) :
    f.formIdeal m hf ≠ 0 := by sorry

end ClassNumberFormula
