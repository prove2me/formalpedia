-- Prove2me | Theorems.hex_90.hex_4d.Thm_ClassNumberFormula_chi_eq_one_implies_split
-- name    : ClassNumberFormula.chi_eq_one_implies_split
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:26:24.373078+00:00
-- url     : https://prove2.me/theorems/904d521e-71d4-5e96-aa3e-b5458667476d
-- title:
--   Kronecker value $1$ implies complete split
-- statement:
--   Let $K/\mathbb{Q}$ be quadratic with Kronecker character $\chi$. If $\chi(p)=1$, then the rational prime $p$ splits completely in $\mathcal{O}_K$: there exist distinct prime ideals $\mathfrak{p},\mathfrak{q}$ with
--
--   $$
--   p\mathcal{O}_K=\mathfrak{p}\mathfrak{q},\qquad N(\mathfrak{p})=N(\mathfrak{q})=p.
--   $$
--
--   **Formalization Note** Splitting-type leaf for `quadratic_ideal_count_at_prime_pow_of_chi_eq_one`.
-- source:
--   Neukirch, Algebraic Number Theory, Ch. I §8

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem chi_eq_one_implies_split (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (hχp : χ p = 1) :
    ∃ 𝔭 𝔮 : Ideal (𝓞 K), 𝔭 ≠ 𝔮 ∧ 𝔭.IsPrime ∧ 𝔮.IsPrime ∧
      Ideal.absNorm 𝔭 = p ∧ Ideal.absNorm 𝔮 = p ∧
      Ideal.span {(p : 𝓞 K)} = 𝔭 * 𝔮 := by sorry

end ClassNumberFormula
