-- Prove2me | Theorems.hex_8e.hex_64.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow_of_chi_eq_zero
-- name    : ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:45:23.45734+00:00
-- url     : https://prove2.me/theorems/8e6425ab-2e51-5edb-8b37-25e6f98b2162
-- title:
--   Ideal count at $p^k$ when $\chi(p)=0$ (ramified)
-- statement:
--   Let $K/\mathbb{Q}$ be quadratic with Kronecker character $\chi$. If $\chi(p)=0$ (the rational prime $p$ ramifies), then for every $k\ge 0$
--
--   $$
--   \#\{I\subseteq\mathcal O_K:N(I)=p^k\}=1.
--   $$
--
--   There is a unique prime ideal $\mathfrak p$ above $p$ with $N(\mathfrak p)=p$ and ramification index $2$, and $\mathfrak p^k$ is the unique ideal of norm $p^k$.
--
--   **Formalization Note** Local ramified case of `quadratic_ideal_count_at_prime_pow`.
-- source:
--   Mission 'Class Number Formula'; Davenport GTM74 Ch.6; Wikipedia Class number formula; local Euler factor for ramified primes

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem quadratic_ideal_count_at_prime_pow_of_chi_eq_zero (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hχp : χ p = 0) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = 1 := by sorry

end ClassNumberFormula
