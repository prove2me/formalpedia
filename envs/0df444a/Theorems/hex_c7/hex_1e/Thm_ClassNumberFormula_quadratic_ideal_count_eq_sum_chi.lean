-- Prove2me | Theorems.hex_c7.hex_1e.Thm_ClassNumberFormula_quadratic_ideal_count_eq_sum_chi
-- name    : ClassNumberFormula.quadratic_ideal_count_eq_sum_chi
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T08:01:22.405729+00:00
-- url     : https://prove2.me/theorems/c71e181f-7c25-448e-b4b6-446b5c1a8050
-- title:
--   Quadratic fields: the ideal-counting function equals $1\mathbin{\ast}\chi$
-- statement:
--   Let $K$ be a quadratic number field, $d=D_K$ its discriminant, and $\chi$ the Dirichlet character modulo $|d|$ given by the Kronecker symbol. For every positive integer $n$, the number of ideals of $\mathcal O_K$ of absolute norm $n$ equals the Dirichlet convolution of the constant function $1$ with $\chi$:
--
--   $$
--   \#\{I\subseteq\mathcal O_K : N(I)=n\} = \sum_{d\mid n}\chi(d).
--   $$
--
--   This is the coefficient form of the Euler-factor identity $\zeta_K(s)=\zeta(s)L(s,\chi)$: both sides are multiplicative, and at a prime power $p^k$ the count of ideals of norm $p^k$ is $k+1$, $1$, or $1$ according as $\chi(p)=1$, $-1$, or $0$ (split, inert, or ramified), matching $\sum_{j=0}^k\chi(p^j)$.
--
--   **Formalization Note** The left-hand side is the cardinality of the subtype of ideals with `Ideal.absNorm I = n`, coerced to $\mathbb C$ so that it can be compared with the $L$-series coefficients of $\chi$.
-- source:
--   Mission 'Class Number Formula' (cc969585), milestone b3130a32 quadratic_dedekindZeta_eq_zeta_mul_L; Davenport, Multiplicative Number Theory, Ch. 6; Wikipedia 'Class number formula' rev 1366411311; hexagon:2611.01108v1 Euler Transport for the Quadratic Dedekind Zeta Function

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem quadratic_ideal_count_eq_sum_chi (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    {n : ℕ} (hn : n ≠ 0) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) =
      ∑ d ∈ n.divisors, χ d := by sorry

end ClassNumberFormula
