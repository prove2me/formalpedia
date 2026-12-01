-- Prove2me | Theorems.hex_6c.hex_cc.Thm_ClassNumberFormula_norm_pos_of_disc_neg
-- name    : ClassNumberFormula.norm_pos_of_disc_neg
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:52:05.293883+00:00
-- url     : https://prove2.me/theorems/6cccfcbd-0f79-561a-b003-2fb626c603bc
-- title:
--   Norms of nonzero integers of $\mathcal{O}_K$ are positive when $m < 0$
-- statement:
--   For $m < 0$, the norm of every nonzero element of $\mathcal{O}_K$ is
--   positive: in coordinates the norm is a sum of squares $u^2 - m v^2$ with
--   $-m > 0$. This positivity is what makes principal scaling invisible on the
--   negative-discriminant track of the correspondence.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem norm_pos_of_disc_neg (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] (hm : m < 0)
    {x : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))} (hx : x ≠ 0) : 0 < Algebra.norm ℤ x := by sorry

end ClassNumberFormula
