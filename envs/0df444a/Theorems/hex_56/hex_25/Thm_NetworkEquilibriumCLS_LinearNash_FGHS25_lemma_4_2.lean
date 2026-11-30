-- Prove2me | Theorems.hex_56.hex_25.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_2
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:07.954388+00:00
-- url     : https://prove2.me/theorems/5625d834-b1d1-4d75-99c1-8b3c6c7dd873
-- title:
--   Mesas are non-positive far from their center (FGHS25 Lemma 4.2)
-- statement:
--   **Lemma 4.2** (FGHS25). Let $\ell>0$, $\Gamma>0$, $p\in[0,1]^2$, $g\in[-1,1]^2$ and $A=(a_c,a_r,a_t,a_l,a_b)\in[0,1]^5$. Then for every $x\in[0,1]^2$ with
--   $$\|x-p\|_\infty\ \ge\ \ell/2+3/\Gamma$$
--   we have
--   $$M(x;p,A,g)\le 0 .$$
--   For example, if $\Gamma\ge12/\ell$ then $M(x;p,A,g)\le0$ whenever $\|x-p\|_\infty\ge3\ell/4$.
--
--   This localizes each mesa: away from its center a mesa cannot contribute to the maximum defining the mesa construction.
--
--   **Formalization Note** $M$ is `mesa ℓ Γ p A g` from the definition `NetworkEquilibriumCLS_LinearNash_FGHS25Mesa`; coordinates are 0-based; $\|\cdot\|_\infty$ is `dInf`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 4.2, Lemma 4.2 (p. 25)

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem lemma_4_2 (ℓ Γ : ℝ) (hℓ : 0 < ℓ) (hΓ : 0 < Γ) (p g : Fin 2 → ℝ) (A : Fin 5 → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hg : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 1)
    (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hd : ℓ / 2 + 3 / Γ ≤ dInf x p) :
    mesa ℓ Γ p A g x ≤ 0 := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
