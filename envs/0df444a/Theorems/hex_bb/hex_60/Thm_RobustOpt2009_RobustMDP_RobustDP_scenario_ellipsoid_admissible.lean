-- Prove2me | Theorems.hex_bb.hex_60.Thm_RobustOpt2009_RobustMDP_RobustDP_scenario_ellipsoid_admissible
-- name    : RobustOpt2009.RobustMDP.RobustDP.scenario_ellipsoid_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:08:17.312141+00:00
-- url     : https://prove2.me/theorems/bb60c2cc-37ec-58ff-b488-9299bb994d3c
-- title:
--   Scenario and ellipsoidal uncertainty models are nonempty closed subsets of the simplex
-- statement:
--   The scenario model (a) and the ellipsoidal model (e) of Section 13.2.1 satisfy the standing assumptions of the robust Bellman recursion: each is a nonempty closed subset of the probability simplex.
--
--   Let $\Delta_n=\{p\in\mathbb R^n_+:\sum_jp(j)=1\}$.
--
--   1. **Scenario model.** Let $p_1,\dots,p_k\in\Delta_n$ with $k\ge1$, and let $\mathcal P=\mathrm{Conv}\{p_1,\dots,p_k\}$. Then $\mathcal P$ is nonempty, closed, and contained in $\Delta_n$.
--   2. **Ellipsoidal model.** Let $q\in\Delta_n$, $H\in\mathbb R^{n\times n}$ and $\rho\in\mathbb R$, and let
--   $$
--   \mathcal P(\rho)=\{p\in\Delta_n:(p-q)^TH(p-q)\le\rho^2\}.
--   $$
--   Then $q\in\mathcal P(\rho)$, and $\mathcal P(\rho)$ is closed and contained in $\Delta_n$.
--
--   Section 13.2.1 assumes all uncertainty sets $\mathcal P^a_{ti}$ are nonempty and closed subsets of $\Delta_n$, and Theorem 13.3.1 relies on this. The lemma confirms that these two examples from the text meet the assumption. Positive definiteness of $H$ is not needed: the reference distribution $q$ always belongs to the set.
--
--   **Formalization Note.** The scenario points are indexed by `Fin (k+1)`, which encodes $k\ge1$. The quadratic form is written as the double sum $\sum_{i,j}(p_i-q_i)H_{ij}(p_j-q_j)$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 'Uncertainty Models', items (a) scenario model and (e) ellipsoidal model, and the standing assumption that the sets P^a_{ti} are nonempty and closed, pp. 347-348. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem scenario_ellipsoid_admissible {n : ℕ} :
    (∀ (k : ℕ) (ps : Fin (k + 1) → Fin n → ℝ), (∀ s, ps s ∈ stdSimplex ℝ (Fin n)) →
      let S : Set (Fin n → ℝ) := convexHull ℝ (Set.range ps)
      S.Nonempty ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n)) ∧
    (∀ (q : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ), q ∈ stdSimplex ℝ (Fin n) →
      let S : Set (Fin n → ℝ) :=
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ ρ ^ 2}
      q ∈ S ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n)) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
