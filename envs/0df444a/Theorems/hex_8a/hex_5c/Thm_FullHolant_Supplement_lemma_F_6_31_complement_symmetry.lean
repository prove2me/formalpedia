-- Prove2me | Theorems.hex_8a.hex_5c.Thm_FullHolant_Supplement_lemma_F_6_31_complement_symmetry
-- name    : FullHolant.Supplement.lemma_F_6_31_complement_symmetry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:53:26.647385+00:00
-- url     : https://prove2.me/theorems/8a5ccbca-e64a-5c07-8eea-ffb70687380e
-- title:
--   Theorem F.6.31 (case $c=0$) — equal endpoints give $\lambda=1$, and complement symmetry with odd $N$ forces each nonzero central coefficient to be $-p$
-- statement:
--   Let $N$ be odd and $\mu_N = \{z \in \mathbb C : z^N = 1\}$.
--
--   1. **Odd roots.** If $\alpha \in \mu_N$ and $\alpha^2 = 1$, then $\alpha = 1$.
--   2. **Equal endpoints.** If the Walsh endpoints satisfy $t = p \neq 0$, then $\lambda = t/p = 1$.
--   3. **Complement symmetry.** Let $p \neq 0$ and $\alpha \in \mu_N$. By alternative (F.22) of Lemma F.6.15 with $\lambda = 1$, a nonzero coefficient pair is $B_I = (-p\alpha^{-1}, -p\alpha)$. If this pair is complement-symmetric, i.e. $-p\alpha^{-1} = -p\alpha$, then
--   $$\alpha = 1 \qquad\text{and}\qquad B_I = (-p, -p).$$
--
--   In the proof of Theorem F.6.31 with $c = 0$, the two-copy output $G_i$ has equal nonzero endpoints $p = \sigma_i^2$ (up to the factor $4$) and complement-symmetric central pairs. If every phase contraction of $G_i$ stayed in the cyclic class $C_N$, this lemma would force each nonzero central coefficient to equal $-\sigma_i^2$. In particular $\sigma_j^2 + \sigma_k^2 = \sigma_i^2$, which contradicts $\sigma_i = -(\sigma_j + \sigma_k)$ and $\sigma_j\sigma_k \neq 0$. Hence some phase contraction leaves $C_N$.
--
--   **Formalization Note.** Item 3 is stated with the general entry $-p\lambda\alpha^{-1}$ specialized to $\lambda = 1$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.31, case p = t = 0, c = 0 ('If every phase contraction of G_i were zero or had transfer class in C_N in Walsh coordinates, its equal nonzero endpoints and Lemma F.6.15 would give λ = 1. Complement symmetry and odd N then force every nonzero central coefficient to be −σ_i^2'), p.F-54 (PDF p.72); alternative (F.22) of Lemma F.6.15, B_I = (−pλα_I^{-1}, −pα_I).

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem lemma_F_6_31_complement_symmetry (N : ℕ) (hN : Odd N) :
    (∀ α : ℂ, α ^ N = 1 → α ^ 2 = 1 → α = 1) ∧
    (∀ p t : ℂ, p ≠ 0 → t = p → t / p = 1) ∧
    (∀ p α : ℂ, p ≠ 0 → α ^ N = 1 →
      -(p * 1 * α⁻¹) = -(p * α) → α = 1 ∧ -(p * α) = -p) := by sorry

end FullHolant.Supplement
