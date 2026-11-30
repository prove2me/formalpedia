-- Prove2me | Theorems.hex_61.hex_f3.Thm_ClassNumberFormula_exists_eq_mul_of_absNorm_mul_coprime
-- name    : ClassNumberFormula.exists_eq_mul_of_absNorm_mul_coprime
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T12:12:23.137591+00:00
-- url     : https://prove2.me/theorems/61f31e95-dcfb-4175-9710-e81a33ce0493
-- title:
--   Factor an ideal of norm mn into norms m and n when gcd(m,n)=1
-- statement:
--   Let $K/\mathbb Q$ be a number field and let $\mathfrak a\subset\mathcal O_K$ satisfy $N\mathfrak a=mn$ with $\gcd(m,n)=1$. Then there exist ideals $\mathfrak b,\mathfrak c$ with
--
--   $$
--   \mathfrak a=\mathfrak b\mathfrak c,\qquad N\mathfrak b=m,\qquad N\mathfrak c=n.
--   $$
--
--   Unique factorization of ideals groups the prime-power factors of $\mathfrak a$ according to whether their norms' rational primes divide $m$ or $n$.
--
--   **Formalization Note** Existence half of the CRT/UFD bijection for fixed-norm ideals.
-- source:
--   CNF e9; CRT/UFD ideal norms; hexagon:2611.01108v1; Mathlib Ideal.absNorm map_mul

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem exists_eq_mul_of_absNorm_mul_coprime (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n)
    (K₀ : Ideal (𝓞 K)) (hK : Ideal.absNorm K₀ = m * n) :
    ∃ I J : Ideal (𝓞 K), I * J = K₀ ∧ Ideal.absNorm I = m ∧ Ideal.absNorm J = n := by sorry

end ClassNumberFormula
