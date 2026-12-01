-- Prove2me | Theorems.hex_a5.hex_1c.Thm_ClassNumberFormula_fundamental_kernel
-- name    : ClassNumberFormula.fundamental_kernel
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:13.014743+00:00
-- url     : https://prove2.me/theorems/a51c9c03-6728-586f-9673-dee404182d2c
-- title:
--   A fundamental discriminant has a unique squarefree kernel
-- statement:
--   Every fundamental discriminant $d$ is built from a unique squarefree kernel
--   $m \notin \{0, 1\}$: either $d = m$ with $m \equiv 1 \pmod 4$, or $d = 4m$ with
--   $m \equiv 2, 3 \pmod 4$ — packaged here as $\mathrm{quadDisc}\, m = d$, where
--   $\mathrm{quadDisc}\, m = m$ if $m \equiv 1 \pmod 4$ and $4m$ otherwise. The kernel
--   has the same sign as $d$.
--
--   This is the entry point of the forms–classes correspondence for fundamental
--   discriminants: the quadratic field of discriminant $d$ is $\mathbb{Q}(\sqrt{m})$,
--   and every layer of the correspondence is built over that model.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem fundamental_kernel (d : ℤ) (hd : IsFundamentalDiscriminant d) :
    ∃ m : ℤ, Squarefree m ∧ m ≠ 0 ∧ m ≠ 1 ∧ quadDisc m = d ∧ (m < 0 ↔ d < 0) := by sorry

end ClassNumberFormula
