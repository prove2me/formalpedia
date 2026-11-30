-- Prove2me | Theorems.hex_d4.hex_3d.Thm_RobustOpt2009_RobustMDP_RobustDP_projection_interval_relaxation
-- name    : RobustOpt2009.RobustMDP.RobustDP.projection_interval_relaxation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:00:39.821568+00:00
-- url     : https://prove2.me/theorems/d43d0de1-31aa-5dca-94f7-47fb42a7445a
-- title:
--   Coordinate projections give a conservative interval relaxation of any uncertainty set
-- statement:
--   Projecting an uncertainty set onto the coordinate axes produces an interval model that contains it. Replacing the original set by this interval model in the robust Bellman recursion (13.3.1) is conservative: each inner worst-case maximum can only increase.
--
--   Let $\mathcal P\subseteq\Delta_n$ be a nonempty set of probability distributions, for example a likelihood set (13.2.1). For each coordinate $j$, let
--
--   $$
--   \underline p(j)=\inf_{p\in\mathcal P}p(j),\qquad\overline p(j)=\sup_{p\in\mathcal P}p(j),
--   $$
--
--   and form the interval model $\mathcal B=\{p:\underline p\le p\le\overline p,\ \sum_jp(j)=1\}$. Then:
--
--   1. $\mathcal P\subseteq\mathcal B$;
--   2. $0\le\underline p(j)\le\overline p(j)\le1$ for every $j$, so $\mathcal B$ is an interval model of type (b) with valid bounds;
--   3. $\mathcal B\subseteq\Delta_n$;
--   4. for every continuation value $v\in\mathbb R^n$,
--   $$
--   \sup_{p\in\mathcal P}\sum_jp(j)v(j)\ \le\ \sup_{p\in\mathcal B}\sum_jp(j)v(j).
--   $$
--
--   This formalizes the remark in Example 13.2.1 that interval models can be obtained by projecting the likelihood uncertainty set onto the coordinate axes. By item 4 and monotonicity of the recursion in the uncertainty sets, the robust values computed with the projected interval model are upper bounds on those of the original model: it is a safe approximation.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1, item (b) interval model and Example 13.2.1 ('interval models can be obtained by projections of the likelihood uncertainty set on the coordinate axes'), pp. 347-348; recursion (13.3.1), p. 350. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem projection_interval_relaxation {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty)
    (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    let lo : Fin n → ℝ := fun j => sInf ((fun p : Fin n → ℝ => p j) '' S)
    let hi : Fin n → ℝ := fun j => sSup ((fun p : Fin n → ℝ => p j) '' S)
    let B : Set (Fin n → ℝ) := {p | (∀ j, lo j ≤ p j ∧ p j ≤ hi j) ∧ ∑ j, p j = 1}
    S ⊆ B ∧ (∀ j, 0 ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ 1) ∧ B ⊆ stdSimplex ℝ (Fin n) ∧
      sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) ≤
        sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' B) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
