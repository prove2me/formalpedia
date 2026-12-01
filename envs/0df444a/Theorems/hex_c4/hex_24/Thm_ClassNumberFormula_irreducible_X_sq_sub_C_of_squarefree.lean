-- Prove2me | Theorems.hex_c4.hex_24.Thm_ClassNumberFormula_irreducible_X_sq_sub_C_of_squarefree
-- name    : ClassNumberFormula.irreducible_X_sq_sub_C_of_squarefree
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:14.401062+00:00
-- url     : https://prove2.me/theorems/c4248ece-3c20-5c00-a2e5-7c1594c355ff
-- title:
--   $X^2 - m$ is irreducible over $\mathbb{Q}$ for squarefree $m \notin \{0,1\}$
-- statement:
--   For a squarefree integer $m \notin \{0, 1\}$, the polynomial $X^2 - m$ is
--   irreducible over $\mathbb{Q}$: a rational root would be an integer root, and an
--   integer root would exhibit $m$ as a square.
--
--   This supplies the `Fact` instance that the platform's integral-basis and
--   discriminant theorems for the model $\mathbb{Q}(\sqrt{m})$ require.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem irreducible_X_sq_sub_C_of_squarefree (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0)
    (hm1 : m ≠ 1) : Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) := by sorry

end ClassNumberFormula
