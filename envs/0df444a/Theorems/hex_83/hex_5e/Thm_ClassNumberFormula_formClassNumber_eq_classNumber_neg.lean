-- Prove2me | Theorems.hex_83.hex_5e.Thm_ClassNumberFormula_formClassNumber_eq_classNumber_neg
-- name    : ClassNumberFormula.formClassNumber_eq_classNumber_neg
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:23.163652+00:00
-- url     : https://prove2.me/theorems/835e4e46-fe53-5c8a-9273-82211d2ab7b4
-- title:
--   Dirichlet: form class number equals class number (negative discriminant)
-- statement:
--   For a fundamental discriminant $d < 0$ and the quadratic number field
--   $K$ of discriminant $d$, the number of proper equivalence classes of binary
--   quadratic forms of discriminant $d$ equals the ideal class number of $K$:
--
--   $$h(d) = h_K.$$
--
--   This is the algebraic half of Dirichlet's class number formula for imaginary
--   quadratic fields: combined with the residue formula for $\zeta_K$ it gives
--   $h(d)$ in terms of $L(1, \chi_d)$. The proof passes through the model
--   $\mathbb{Q}(\sqrt{m})$ for the squarefree kernel $m$ of $d$, where forms and
--   ideal classes are in explicit bijection, and transports along the isomorphism
--   between $K$ and the model that the discriminant determines.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem formClassNumber_eq_classNumber_neg (d : ℤ) (hd : IsFundamentalDiscriminant d)
    (hneg : d < 0) (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hdK : discr K = d) :
    formClassNumber d = NumberField.classNumber K := by sorry

end ClassNumberFormula
