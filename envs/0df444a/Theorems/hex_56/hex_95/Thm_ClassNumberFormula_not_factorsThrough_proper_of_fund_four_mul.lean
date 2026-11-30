-- Prove2me | Theorems.hex_56.hex_95.Thm_ClassNumberFormula_not_factorsThrough_proper_of_fund_four_mul
-- name    : ClassNumberFormula.not_factorsThrough_proper_of_fund_four_mul
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T14:16:39.882597+00:00
-- url     : https://prove2.me/theorems/56954b87-e3bd-5c22-b3bb-ce6f3ac400cb
-- title:
--   Fundamental $d=4m$ with $m\equiv2,3\pmod4$ squarefree: no proper factoring
-- statement:
--   Let $d=4m_0$ with $m_0$ squarefree, $m_0\equiv2$ or $3\pmod4$, $|d|>2$, and let $\chi$ be the Kronecker character modulo $|d|$. Then $\chi$ does not factor through any proper divisor of $|d|$.
--
--   This is the even-fundamental-discriminant case of Kronecker primitivity.
--
--   **Formalization Note** Matches the second disjunct of platform `IsFundamentalDiscriminant`.
-- source:
--   CNF e10; hexagon:2611.01108v1; case-split IsFundamentalDiscriminant

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField DirichletCharacter

namespace ClassNumberFormula

theorem not_factorsThrough_proper_of_fund_four_mul (d : ℤ)
    (hd : 2 < |d|) (h1 : d ≠ 1) (m0 : ℤ) (heq : d = 4 * m0)
    (hm0 : m0 % 4 = 2 ∨ m0 % 4 = 3) (hsq : Squarefree m0)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ))
    (m : ℕ) (hm : m ∣ d.natAbs) (hm_lt : m < d.natAbs) :
    ¬ DirichletCharacter.FactorsThrough χ m := by sorry

end ClassNumberFormula
