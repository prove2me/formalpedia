-- Prove2me | Theorems.hex_58.hex_5d.Thm_RobustOpt2009_RobustMDP_RobustDP_ellipsoid_radius
-- name    : RobustOpt2009.RobustMDP.RobustDP.ellipsoid_radius
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:20.960607+00:00
-- url     : https://prove2.me/theorems/585d347b-df95-53ec-8534-fd310b1fc386
-- title:
--   Ellipsoidal model: nested in the radius, and radius 0 gives $\{q\}$ when $H\succ0$
-- statement:
--   For the ellipsoidal uncertainty model (e) of Section 13.2.1 with a positive definite shape matrix, the uncertainty sets grow with the radius, and radius $0$ gives exactly the reference distribution.
--
--   Let $q\in\Delta_n$ and let $H\in\mathbb R^{n\times n}$ be positive definite, $H\succ0$. For $r\in\mathbb R$, consider
--
--   $$
--   \mathcal E(r)=\{p\in\Delta_n:\ (p-q)^TH(p-q)\le r^2\}.
--   $$
--
--   Then:
--
--   1. if $0\le r\le r'$, then $\mathcal E(r)\subseteq\mathcal E(r')$;
--   2. $\mathcal E(0)=\{q\}$.
--
--   So the radius $\rho$ in the ellipsoidal model $\{(p-q)^TH(p-q)\le\rho^2\}$ plays the same role as the uncertainty level of the likelihood and entropy models. At $\rho=0$ the robust problem is the nominal one with transition law $q$. Enlarging $\rho$ enlarges nature's options, and with them the robust values of Theorem 13.3.1, by monotonicity of the recursion in the uncertainty sets.
--
--   **Formalization Note.** The quadratic form is written as the double sum $\sum_{i,j}(p_i-q_i)H_{ij}(p_j-q_j)$. Positive definiteness is Mathlib's `Matrix.PosDef`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 'Uncertainty Models', item (e) ellipsoidal model P(rho) = {p in Delta_n : (p-q)^T H (p-q) <= rho^2}, q in Delta_n, H > 0, p. 348. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem ellipsoid_radius {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) :
    let E : ℝ → Set (Fin n → ℝ) := fun r =>
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ r ^ 2}
    (∀ r r' : ℝ, 0 ≤ r → r ≤ r' → E r ⊆ E r') ∧ E 0 = {q} := by sorry

end RobustOpt2009.RobustMDP.RobustDP
