-- Prove2me | Theorems.hex_50.hex_85.Thm_ClassNumberFormula_chi_eq_neg_one_implies_inert
-- name    : ClassNumberFormula.chi_eq_neg_one_implies_inert
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:26:25.241059+00:00
-- url     : https://prove2.me/theorems/50851751-ae84-5958-b341-7355775dde96
-- title:
--   Kronecker value $-1$ implies inert prime
-- statement:
--   Let $K/\mathbb{Q}$ be quadratic with Kronecker character $\chi$. If $\chi(p)=-1$, then $p$ remains inert: $p\mathcal{O}_K$ is itself a prime ideal $\mathfrak{P}$ of absolute norm $p^2$.
--
--   **Formalization Note** Inert-type leaf for `quadratic_ideal_count_at_prime_pow_of_chi_eq_neg_one`.
-- source:
--   Neukirch, Algebraic Number Theory, Ch. I §8

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem chi_eq_neg_one_implies_inert (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (hχp : χ p = -1) :
    ∃ 𝔓 : Ideal (𝓞 K), 𝔓.IsPrime ∧ Ideal.absNorm 𝔓 = p ^ 2 ∧
      Ideal.span {(p : 𝓞 K)} = 𝔓 := by sorry

end ClassNumberFormula
