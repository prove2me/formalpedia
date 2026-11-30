-- Prove2me | Theorems.hex_76.hex_b1.Thm_ClassNumberFormula_BinaryQuadForm_c_pos_of_disc_neg
-- name    : ClassNumberFormula.BinaryQuadForm.c_pos_of_disc_neg
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:14.742708+00:00
-- url     : https://prove2.me/theorems/76b1b1dc-3c1a-5924-889b-a6a579ae8a6e
-- title:
--   For negative discriminant and $a > 0$, also $c > 0$
-- statement:
--   If a binary quadratic form has negative discriminant and positive leading
--   coefficient, its last coefficient is positive too: $4ac = b^2 - d > 0$. This is
--   the positive-definiteness of forms of negative discriminant, in coefficient
--   form.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.c_pos_of_disc_neg (f : BinaryQuadForm) {d : ℤ} (hf : f.disc = d)
    (hd : d < 0) (ha : 0 < f.a) : 0 < f.c := by sorry

end ClassNumberFormula
