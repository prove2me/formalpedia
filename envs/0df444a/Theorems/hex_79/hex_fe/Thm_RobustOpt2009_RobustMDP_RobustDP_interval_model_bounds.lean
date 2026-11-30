-- Prove2me | Theorems.hex_79.hex_fe.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_model_bounds
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_model_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:35.178097+00:00
-- url     : https://prove2.me/theorems/79fed5f0-eb04-5f8b-9fcb-c169121930cc
-- title:
--   Interval model: explicit two-sided bounds on the expected continuation value
-- statement:
--   For the interval uncertainty model (b), the expected continuation value $\sum_jp(j)v(j)$ of every admissible distribution obeys explicit two-sided bounds in terms of the interval endpoints. Consequently, so does the inner maximum of the robust Bellman recursion (13.3.1).
--
--   Let $\underline p,\overline p\in\mathbb R^n$ and let $p$ belong to the interval model
--
--   $$
--   \mathcal P=\Big\{p:\ \underline p\le p\le\overline p,\ \sum_jp(j)=1\Big\}.
--   $$
--
--   Let $v\in\mathbb R^n$ satisfy $L\le v(j)\le U$ for all $j$. Then
--
--   $$
--   \underline p^Tv+\Big(1-\sum_j\underline p(j)\Big)L\ \le\ p^Tv\ \le\ \underline p^Tv+\Big(1-\sum_j\underline p(j)\Big)U,
--   $$
--
--   $$
--   \overline p^Tv-\Big(\sum_j\overline p(j)-1\Big)U\ \le\ p^Tv\ \le\ \overline p^Tv-\Big(\sum_j\overline p(j)-1\Big)L.
--   $$
--
--   The free mass $1-\sum_j\underline p(j)$ above the lower bounds, and the slack $\sum_j\overline p(j)-1$ below the upper bounds, are what nature can move around. Their size controls how far the worst case can depart from the endpoint values. Taking the supremum over $p\in\mathcal P$ gives closed-form bounds on $\max_{p\in\mathcal P^a_{ti}}p^Tv_{t+1}$ in (13.3.1), with $L=\min_jv_{t+1}(j)$ and $U=\max_jv_{t+1}(j)$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 item (b) interval model, p. 347; recursion (13.3.1) of Theorem 13.3.1 and Section 13.3.1 'Tractability Issues' (maximizing a linear form over P^a_{ti}), pp. 350-351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_model_bounds {n : ℕ} (lo hi v : Fin n → ℝ) (L U : ℝ)
    (hv : ∀ j, L ≤ v j ∧ v j ≤ U) (p : Fin n → ℝ)
    (hp : (∀ j, lo j ≤ p j ∧ p j ≤ hi j) ∧ ∑ j, p j = 1) :
    (∑ j, lo j * v j + (1 - ∑ j, lo j) * L ≤ ∑ j, p j * v j ∧
      ∑ j, p j * v j ≤ ∑ j, lo j * v j + (1 - ∑ j, lo j) * U) ∧
    (∑ j, hi j * v j - (∑ j, hi j - 1) * U ≤ ∑ j, p j * v j ∧
      ∑ j, p j * v j ≤ ∑ j, hi j * v j - (∑ j, hi j - 1) * L) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
