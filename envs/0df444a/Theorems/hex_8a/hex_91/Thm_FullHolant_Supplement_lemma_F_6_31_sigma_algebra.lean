-- Prove2me | Theorems.hex_8a.hex_91.Thm_FullHolant_Supplement_lemma_F_6_31_sigma_algebra
-- name    : FullHolant.Supplement.lemma_F_6_31_sigma_algebra
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:53.109135+00:00
-- url     : https://prove2.me/theorems/8a919802-06d8-53c2-b98c-270b261d4714
-- title:
--   Theorem F.6.31 (σ-algebra) — $1 + r_1 + r_2 + r_3 = 0$, a pair with $\sigma_j^2 + \sigma_k^2 \ne 0$, and $\sigma_j^2 + \sigma_k^2 \ne \sigma_i^2$ when $c = 0$
-- statement:
--   Let $\sigma_1, \sigma_2, \sigma_3 \in \mathbb C$ be the Walsh coefficient-pair values in the quaternary odd-cyclic case, and put $c = \sigma_1 + \sigma_2 + \sigma_3$.
--
--   1. **Central values of the mountain.** If $c \neq 0$ and $r_\ell = 2\sigma_\ell/c - 1$, then
--   $$1 + r_1 + r_2 + r_3 = 0.$$
--   2. **A good pair exists.** If $\sigma_1 \neq 0$, then at least one of $\sigma_2^2 + \sigma_3^2$, $\sigma_1^2 + \sigma_3^2$, $\sigma_1^2 + \sigma_2^2$ is nonzero. Otherwise subtracting the relations gives $2\sigma_1^2 = 0$.
--   3. **The contradiction for $c = 0$.** If $\sigma_i + \sigma_j + \sigma_k = 0$ and $\sigma_j\sigma_k \neq 0$, then
--   $$\sigma_j^2 + \sigma_k^2 \neq \sigma_i^2 = (\sigma_j + \sigma_k)^2.$$
--   4. **Two nonzero pairs.** If $c = 0$ and $\sigma_3 = 0$, then $\sigma_2 = -\sigma_1$.
--
--   Item 1 identifies the normalized mountain added when $c \neq 0$. Items 2–4 handle $c = 0$: item 4 gives the factorization case with values $\sigma, -\sigma$, item 2 selects the pair $i$ placed at $12 \mid 34$, and item 3 shows that the two-copy output $G_i$ has a phase contraction outside the cyclic transfer group.
--
--   **Formalization Note.** Item 2 is stated for $\sigma_1 \neq 0$, which is enough when all three values are nonzero.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.31, case p = t = 0 ('r_ℓ = 2σ_ℓ/c − 1, 1 + r_1 + r_2 + r_3 = 1 + 2c/c − 3 = 0 ... Two nonzero Walsh pairs have values σ, −σ ... Choose distinct i, j, k with {i,j,k} = {1,2,3} and σ_j^2 + σ_k^2 ≠ 0, which exists since otherwise subtraction would give 2σ_i^2 = 0 ... σ_j^2 + σ_k^2 = σ_i^2 = (σ_j + σ_k)^2, because σ_i = −(σ_j + σ_k), contradicting σ_jσ_k ≠ 0'), pp.F-52–F-53 (PDF pp.70–71).

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_31_sigma_algebra :
    (∀ σ₁ σ₂ σ₃ : ℂ, σ₁ + σ₂ + σ₃ ≠ 0 →
      1 + (2 * σ₁ / (σ₁ + σ₂ + σ₃) - 1) + (2 * σ₂ / (σ₁ + σ₂ + σ₃) - 1) +
        (2 * σ₃ / (σ₁ + σ₂ + σ₃) - 1) = 0) ∧
    (∀ σ₁ σ₂ σ₃ : ℂ, σ₁ ≠ 0 →
      σ₂ ^ 2 + σ₃ ^ 2 ≠ 0 ∨ σ₁ ^ 2 + σ₃ ^ 2 ≠ 0 ∨ σ₁ ^ 2 + σ₂ ^ 2 ≠ 0) ∧
    (∀ σi σj σk : ℂ, σi + σj + σk = 0 → σj * σk ≠ 0 → σj ^ 2 + σk ^ 2 ≠ σi ^ 2) ∧
    (∀ σ₁ σ₂ : ℂ, σ₁ + σ₂ + 0 = 0 → σ₂ = -σ₁) := by sorry

end FullHolant.Supplement
