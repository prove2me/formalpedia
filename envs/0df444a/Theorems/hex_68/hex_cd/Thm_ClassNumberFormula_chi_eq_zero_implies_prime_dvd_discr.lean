-- Prove2me | Theorems.hex_68.hex_cd.Thm_ClassNumberFormula_chi_eq_zero_implies_prime_dvd_discr
-- name    : ClassNumberFormula.chi_eq_zero_implies_prime_dvd_discr
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:26:23.763087+00:00
-- url     : https://prove2.me/theorems/68cd8764-42f5-5080-adbf-d2285e12a649
-- title:
--   Kronecker character vanishing implies discriminant divisibility
-- statement:
--   Let $K/\mathbb{Q}$ be a number field and let $\chi$ be the Dirichlet character of modulus $|\mathrm{disc}\,K|$ that agrees with the Kronecker symbol $\bigl(\frac{\mathrm{disc}\,K}{\,\cdot\,}\bigr)$. If $p$ is a rational prime with $\chi(p)=0$, then
--
--   $$
--   p \mid \mathrm{disc}\,K.
--   $$
--
--   Indeed $\chi(p)=0$ forces the Kronecker symbol to vanish: for odd $p$ this is the Jacobi symbol $\bigl(\frac{\mathrm{disc}\,K}{p}\bigr)=0$, hence $p$ and $\mathrm{disc}\,K$ are not coprime; for $p=2$ the Kronecker symbol is $\chi_8(\mathrm{disc}\,K)$, which vanishes precisely when the discriminant is even.
--
--   **Formalization Note** First arithmetic step in the ramified local count `quadratic_ideal_count_at_prime_pow_of_chi_eq_zero`.
-- source:
--   Neukirch, Algebraic Number Theory, Ch. I §8 / standard Kronecker–discriminant dictionary for quadratic fields

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem chi_eq_zero_implies_prime_dvd_discr (K : Type*) [Field K] [NumberField K]
    [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (hχp : χ p = 0) :
    (p : ℤ) ∣ discr K := by sorry

end ClassNumberFormula
