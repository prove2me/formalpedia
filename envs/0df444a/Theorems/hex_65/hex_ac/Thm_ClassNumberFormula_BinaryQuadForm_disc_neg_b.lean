-- Prove2me | Theorems.hex_65.hex_ac.Thm_ClassNumberFormula_BinaryQuadForm_disc_neg_b
-- name    : ClassNumberFormula.BinaryQuadForm.disc_neg_b
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:14.711516+00:00
-- url     : https://prove2.me/theorems/65acb020-7a55-5174-a133-b69bd267da96
-- title:
--   Negating the middle coefficient preserves the discriminant
-- statement:
--   Replacing $b$ by $-b$ in a binary quadratic form does not change its
--   discriminant $b^2 - 4ac$. The twisted form $\langle a, -b, c\rangle$ is the
--   form-side shadow of conjugating an ideal in a quadratic field.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.disc_neg_b (f : BinaryQuadForm) :
    (⟨f.a, -f.b, f.c⟩ : BinaryQuadForm).disc = f.disc := by sorry

end ClassNumberFormula
