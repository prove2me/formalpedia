-- Prove2me | Theorems.hex_78.hex_90.Thm_ClassNumberFormula_BinaryQuadForm_properlyEquivalent_formsOfDisc_equivalence
-- name    : ClassNumberFormula.BinaryQuadForm.properlyEquivalent_formsOfDisc_equivalence
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:14.718995+00:00
-- url     : https://prove2.me/theorems/78900aff-6af4-5b1e-b9ca-7ee8b3bbb032
-- title:
--   Proper equivalence is an equivalence relation on forms of fixed discriminant
-- statement:
--   Proper equivalence restricts to an equivalence relation on the type of
--   forms of a fixed discriminant $d$ (positive-definite forms when $d < 0$). This
--   is the relation quotiented in the definition of the form class number $h(d)$.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.properlyEquivalent_formsOfDisc_equivalence (d : ℤ) :
    Equivalence (fun f g : FormsOfDisc d => BinaryQuadForm.ProperlyEquivalent f.1 g.1) := by sorry

end ClassNumberFormula
