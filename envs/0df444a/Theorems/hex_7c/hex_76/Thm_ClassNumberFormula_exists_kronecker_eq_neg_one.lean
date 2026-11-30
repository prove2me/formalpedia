-- Prove2me | Theorems.hex_7c.hex_76.Thm_ClassNumberFormula_exists_kronecker_eq_neg_one
-- name    : ClassNumberFormula.exists_kronecker_eq_neg_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T08:01:11.621083+00:00
-- url     : https://prove2.me/theorems/7c768e7f-8d0d-59ca-8229-887708c92d93
-- title:
--   The Kronecker character of a quadratic field takes the value $-1$
-- statement:
--   Let $K$ be a quadratic number field, $d = D_K$ its discriminant, and $\chi$ the Dirichlet character modulo $|d|$ given by the Kronecker symbol, $\chi(n)=\bigl(\frac{d}{n}\bigr)$. Then there exists a natural number $n$ with
--
--   $$
--   \chi(n) = -1.
--   $$
--
--   A quadratic field has $|d|>1$, and the Kronecker symbol attached to a fundamental discriminant of absolute value greater than $1$ is a nonprincipal real character, so it takes the value $-1$. This supplies the witness that $\chi$ is not the trivial character, which is the hypothesis used to continue $L(s,\chi)$ holomorphically through $s=1$.
--
--   **Formalization Note** The witness $n$ need not be coprime to $|d|$ in the statement; if $\chi(n)=-1$ then automatically $n$ is a unit modulo $|d|$, since a Dirichlet character vanishes at non-units.
-- source:
--   Mission 'Class Number Formula' (cc969585), milestone b3130a32 quadratic_dedekindZeta_eq_zeta_mul_L; Davenport, Multiplicative Number Theory, Ch. 6; Wikipedia 'Class number formula' rev 1366411311; hexagon:2611.01108v1 Euler Transport for the Quadratic Dedekind Zeta Function

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem exists_kronecker_eq_neg_one (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ)) :
    ∃ n : ℕ, χ n = -1 := by sorry

end ClassNumberFormula
