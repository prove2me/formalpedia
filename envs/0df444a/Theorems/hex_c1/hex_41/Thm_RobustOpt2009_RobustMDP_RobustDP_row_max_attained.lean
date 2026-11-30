-- Prove2me | Theorems.hex_c1.hex_41.Thm_RobustOpt2009_RobustMDP_RobustDP_row_max_attained
-- name    : RobustOpt2009.RobustMDP.RobustDP.row_max_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:41:20.939568+00:00
-- url     : https://prove2.me/theorems/c1411981-4f70-46d0-83ff-e3fd8e33c633
-- title:
--   Linear functionals attain their maximum on closed subsets of the simplex
-- statement:
--   Let $S\subseteq\Delta_n=\{p\in\mathbb R^n: p\ge0,\ \sum_j p(j)=1\}$ be a nonempty closed set of probability vectors, and let $v\in\mathbb R^n$. Then there is $p^\ast\in S$ such that
--   $$\sum_j p^\ast(j)v(j)=\max_{p\in S}\sum_j p(j)v(j).$$
--   The value $\sum_j p^\ast(j)v(j)$ is the greatest element of $\{\sum_j p(j)v(j): p\in S\}$.
--
--   The proof of Theorem 13.3.1 uses this fact for every uncertainty row $P^a_{ti}$. It guarantees that the inner maxima in the robust recursion are attained and that a worst-case nature policy (13.3.3) exists.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Chapter 13, Section 13.3.1, remark after Theorem 13.3.1 (closedness 'makes all the required maxima attainable'), p. 351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem row_max_attained {n : ℕ} (S : Set (Fin n → ℝ)) (hne : S.Nonempty) (hc : IsClosed S)
    (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    ∃ p ∈ S, IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) (∑ j, p j * v j) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
