-- Prove2me | Theorems.hex_5d.hex_5d.Thm_ClassNumberFormula_formClassNumber_eq_classNumber_model_neg
-- name    : ClassNumberFormula.formClassNumber_eq_classNumber_model_neg
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:23.116404+00:00
-- url     : https://prove2.me/theorems/5d5d0e2b-e982-5477-adab-35448de874fc
-- title:
--   Form class number equals class number in the model (negative discriminant)
-- statement:
--   In the model $K = \mathbb{Q}(\sqrt{m})$ with
--   $d = \mathrm{quadDisc}\, m < 0$, the form class number $h(d)$ equals the
--   class number of $K$: the form class number is the cardinality of the quotient
--   of forms by proper equivalence, the equivalence with the class group
--   identifies the cardinalities, and the class number is by definition the
--   cardinality of the class group.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem formClassNumber_eq_classNumber_model_neg (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0)
    (hm1 : m ≠ 1) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hmneg : quadDisc m < 0) :
    formClassNumber (quadDisc m) = NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by sorry

end ClassNumberFormula
