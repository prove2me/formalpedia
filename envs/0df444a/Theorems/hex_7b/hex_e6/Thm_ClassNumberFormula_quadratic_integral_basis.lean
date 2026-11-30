-- Prove2me | Theorems.hex_7b.hex_e6.Thm_ClassNumberFormula_quadratic_integral_basis
-- name    : ClassNumberFormula.quadratic_integral_basis
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-29T21:22:26.658136+00:00
-- url     : https://prove2.me/theorems/7be6d1b8-e5ad-4dfe-8a70-c822e03957b0
-- title:
--   Integral basis of $\mathbb{Q}(\sqrt{m})$ for squarefree $m$
-- statement:
--   Let $m$ be a squarefree integer, $m \notin \{0, 1\}$, and let
--   $K = \mathbb{Q}(\sqrt{m})$. Then the ring of integers of $K$ has the integral basis
--   $\{1, \sqrt{m}\}$ when $m \equiv 2, 3 \pmod 4$, and
--   $\{1, (1 + \sqrt{m})/2\}$ when $m \equiv 1 \pmod 4$.
--   The content beyond exhibiting two algebraic integers is the *maximality*: every
--   algebraic integer of $K$ is an integral combination of the two basis elements,
--   which is the usual trace-and-norm denominator argument. Together with
--   `ClassNumberFormula.quadratic_discr_of_integral_basis` this computes the
--   discriminant of $\mathbb{Q}(\sqrt{m})$.
-- source:
--   Standard algebraic number theory: ring of integers of a quadratic field; see e.g. Marcus, Number Fields, Ch. 2, Thm. 11, or Narkiewicz, Ch. 2.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem quadratic_integral_basis (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    ∃ b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))),
      (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1 ∧
      (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) =
        (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2
         else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by sorry

end ClassNumberFormula
