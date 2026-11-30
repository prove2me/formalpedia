-- Prove2me | Theorems.hex_a6.hex_b8.Thm_FullHolant_Supplement_lemma_F_6_30_phase_map
-- name    : FullHolant.Supplement.lemma_F_6_30_phase_map
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:40:50.038271+00:00
-- url     : https://prove2.me/theorems/a6b8b72a-1db5-5ed4-ab3f-5f6f42986e8f
-- title:
--   Lemma F.6.30 — the phase map of four cyclic attachments
-- statement:
--   Fix an integer $N \ge 3$ and let $\mu_N$ be the group of complex $N$-th roots of unity. Consider the phase map
--
--   $$\Phi : \mu_N^4 \to \mu_N^4, \qquad (r_1,r_2,r_3,r_4) \longmapsto (R, r_{12}, r_{13}, r_{14}), \qquad R = \prod_{i=1}^4 r_i,\quad r_I = \prod_{i \in I} r_i,$$
--
--   which records how four cyclic binary attachments act on the Walsh coefficients of a quaternary signature. Write $(\mu_N)^2 = \{z^2 : z \in \mu_N\}$. Then:
--
--   1. A target $(R,u,v,w) \in \mu_N^4$ lies in the image of $\Phi$ exactly when
--   $$\frac{uvw}{R} \in (\mu_N)^2.$$
--   2. If $N$ is odd, $\Phi$ is a bijection of $\mu_N^4$.
--
--   This is the phase-map part of Lemma F.6.30. It determines which Walsh phase patterns can be produced by attaching cyclic binary representatives to the four variables of a quaternary signature in the odd-cyclic case.
--
--   **Formalization Note.** $\mu_N = \{z \in \mathbb{C} : z^N = 1\}$, and quadruples are functions `Fin 4 → ℂ` (index $i$ is $r_{i+1}$). Bijectivity is stated as injectivity together with surjectivity onto $\mu_N^4$. The gadget part of Lemma F.6.30 (the Walsh form $\tilde h_y = \tilde q_y \prod_i r_i^{y_i}$ of the attached output) is not included.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.30, p.F-51 (PDF p.69), the phase map and Eq. (F.31); the phase-map calculation is cited there as [LM26a, Lemma 7.3].

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

/-- **Lemma F.6.30 (the phase map).** -/
theorem lemma_F_6_30_phase_map (N : ℕ) (hN : 3 ≤ N) :
    (∀ R u v w : ℂ, R ^ N = 1 → u ^ N = 1 → v ^ N = 1 → w ^ N = 1 →
      ((∃ r : Fin 4 → ℂ, (∀ i, r i ^ N = 1) ∧ r 0 * r 1 * r 2 * r 3 = R ∧
          r 0 * r 1 = u ∧ r 0 * r 2 = v ∧ r 0 * r 3 = w) ↔
        ∃ z : ℂ, z ^ N = 1 ∧ u * v * w / R = z ^ 2)) ∧
    (Odd N →
      (∀ r r' : Fin 4 → ℂ, (∀ i, r i ^ N = 1) → (∀ i, r' i ^ N = 1) →
        r 0 * r 1 * r 2 * r 3 = r' 0 * r' 1 * r' 2 * r' 3 → r 0 * r 1 = r' 0 * r' 1 →
        r 0 * r 2 = r' 0 * r' 2 → r 0 * r 3 = r' 0 * r' 3 → r = r') ∧
      (∀ R u v w : ℂ, R ^ N = 1 → u ^ N = 1 → v ^ N = 1 → w ^ N = 1 →
        ∃ r : Fin 4 → ℂ, (∀ i, r i ^ N = 1) ∧ r 0 * r 1 * r 2 * r 3 = R ∧
          r 0 * r 1 = u ∧ r 0 * r 2 = v ∧ r 0 * r 3 = w)) := by sorry

end FullHolant.Supplement
