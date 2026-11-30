-- Prove2me | Theorems.hex_d5.hex_63.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow_of_chi_eq_one
-- name    : ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:45:40.361631+00:00
-- url     : https://prove2.me/theorems/d563f8de-632f-4d00-9650-a83cdb67e026
-- title:
--   Ideal count at $p^k$ when $\chi(p)=1$ (split)
-- statement:
--   Let $K/\mathbb{Q}$ be quadratic with Kronecker character $\chi$. If $\chi(p)=1$ (the rational prime $p$ splits), then for every $k\ge 0$
--
--   $$
--   \#\{I\subseteq\mathcal O_K:N(I)=p^k\}=k+1.
--   $$
--
--   Indeed there are two distinct prime ideals $\mathfrak p,\mathfrak q$ of norm $p$, and the ideals of norm $p^k$ are precisely $\mathfrak p^a\mathfrak q^{k-a}$ for $a=0,\ldots,k$.
--
--   **Formalization Note** Local split case of `quadratic_ideal_count_at_prime_pow`.
-- source:
--   Mission 'Class Number Formula'; Davenport GTM74 Ch.6; Wikipedia Class number formula; local Euler factor for split primes

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem quadratic_ideal_count_at_prime_pow_of_chi_eq_one (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hχp : χ p = 1) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = (k + 1 : ℂ) := by sorry

end ClassNumberFormula
