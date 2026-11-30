-- Prove2me | Theorems.hex_b8.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_model_admissible
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_model_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:12.665853+00:00
-- url     : https://prove2.me/theorems/b89d08ad-365d-52cd-a92e-3c9ef43a2bb3
-- title:
--   The entropy (KL) uncertainty model: Gibbs' inequality and admissibility
-- statement:
--   The entropy uncertainty model (d) of Section 13.2.1 satisfies the standing assumptions of the robust Bellman recursion whenever the uncertainty level is nonnegative. The Kullback–Leibler divergence defining it is nonnegative (Gibbs' inequality).
--
--   Let $q\in\Delta_n$ be a reference distribution with $q(j)>0$ for all $j$, and let $\rho\in\mathbb R$. The entropy model is
--
--   $$
--   \mathcal P(\rho)=\Big\{p\in\Delta_n:\ D(p\|q)=\sum_{j=1}^np(j)\ln\frac{p(j)}{q(j)}\le\rho\Big\},
--   $$
--
--   with the convention $0\ln0=0$. Then:
--
--   1. $D(p\|q)\ge0$ for every $p\in\Delta_n$ (Gibbs' inequality). In particular, $\mathcal P(\rho)=\emptyset$ when $\rho<0$.
--   2. If $\rho\ge0$, then $q\in\mathcal P(\rho)$, so the set is nonempty.
--   3. $\mathcal P(\rho)$ is closed.
--   4. $\mathcal P(\rho)\subseteq\Delta_n$.
--
--   So for every uncertainty level $\rho\ge0$, the entropy model is a nonempty closed subset of the simplex, as Section 13.2.1 requires of all sets $\mathcal P^a_{ti}$ ("for technical reasons"). Theorem 13.3.1 therefore applies to it.
--
--   **Formalization Note.** Lean's `Real.log 0 = 0` implements the convention $0\ln0=0$. The positivity of $q$ is used both for closedness and for Gibbs' inequality.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 'Uncertainty Models', item (d) entropy model and the standing assumption that the sets P^a_{ti} are nonempty and closed, p. 348. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_model_admissible {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ : ℝ) :
    let S : Set (Fin n → ℝ) :=
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ}
    (∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ ∑ j, p j * Real.log (p j / q j)) ∧
      (0 ≤ ρ → q ∈ S) ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
