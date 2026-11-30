-- Prove2me | Theorems.hex_6d.hex_e0.Thm_ClassNumberFormula_dvd_discr_implies_ramified
-- name    : ClassNumberFormula.dvd_discr_implies_ramified
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T14:00:46.934069+00:00
-- url     : https://prove2.me/theorems/6de03dd4-8a5e-5e46-8b46-e899699f19a6
-- title:
--   Discriminant primes ramify in quadratic fields
-- statement:
--   Let $K/\mathbb{Q}$ be a quadratic number field and let $p$ be a rational prime dividing $\mathrm{disc}\,K$. Then $p$ ramifies in $\mathcal{O}_K$: there exists a prime ideal $\mathfrak{p}$ of $\mathcal{O}_K$ such that
--
--   $$
--   (p)=\mathfrak{p}^2\qquad\text{and}\qquad N(\mathfrak{p})=p.
--   $$
--
--   In particular $\mathfrak{p}$ is the unique prime of $\mathcal{O}_K$ lying above $p$, with ramification index $2$ and inertia degree $1$.
--
--   **Formalization Note** Existence/structure leaf for `quadratic_ideal_count_at_prime_pow_of_dvd_discr`.
-- source:
--   Neukirch, Algebraic Number Theory, Ch. I §8; Dedekind–Kummer for quadratic fields

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem dvd_discr_implies_ramified (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (p : ℕ) (hp : p.Prime) (hdvd : (p : ℤ) ∣ discr K) :
    ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ Ideal.absNorm 𝔭 = p ∧
      Ideal.span {(p : 𝓞 K)} = 𝔭 ^ 2 := by sorry

end ClassNumberFormula
