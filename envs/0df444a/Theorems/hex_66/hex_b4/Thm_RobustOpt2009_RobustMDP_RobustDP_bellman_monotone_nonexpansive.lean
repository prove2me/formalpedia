-- Prove2me | Theorems.hex_66.hex_b4.Thm_RobustOpt2009_RobustMDP_RobustDP_bellman_monotone_nonexpansive
-- name    : RobustOpt2009.RobustMDP.RobustDP.bellman_monotone_nonexpansive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:36:55.387137+00:00
-- url     : https://prove2.me/theorems/66b45b90-ee71-50af-9aaa-a3eb2f8ef175
-- title:
--   The robust Bellman operator is monotone and sup-norm nonexpansive
-- statement:
--   The one-step robust Bellman operator of the recursion (13.3.1) is monotone and nonexpansive in the sup norm. The same holds for each individual action value.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$. Its uncertainty sets $\mathcal P_t(i,a)$ are nonempty, closed subsets of the probability simplex. For a stage $t<N$ and a continuation value $v\in\mathbb R^n$, write
--
--   $$
--   Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_j p_j v_j,\qquad (T_t v)(i)=\min_{a} Q_t(i,a;v).
--   $$
--
--   Then for all $v,w\in\mathbb R^n$:
--
--   1. **Monotonicity.** If $v\le w$ componentwise, then $T_t v\le T_t w$.
--   2. **Nonexpansiveness.** If $|v_j-w_j|\le K$ for all $j$, then $|(T_tv)(i)-(T_tw)(i)|\le K$ for every state $i$.
--   3. **Same for action values.** Under the same hypothesis, $|Q_t(i,a;v)-Q_t(i,a;w)|\le K$ for every $i$ and $a$; this is the fixed-strategy operator of (13.3.4).
--
--   These are the basic stability properties of the backward recursion of Theorem 13.3.1. Errors in the continuation value are never amplified from one stage to the next. Combined with backward induction, this bounds the effect of approximate value functions on the computed robust values.
--
--   **Formalization Note.** $T_t v$ is written as `⨅ a, Robust.actionValue M t i a v`, the expression inside the minimum of (13.3.1).
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3, recursions (13.3.1) and (13.3.4), Theorem 13.3.1, pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem bellman_monotone_nonexpansive {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (t : Fin N) (v w : Fin n → ℝ) :
    ((∀ j, v j ≤ w j) → ∀ i : Fin n,
      (⨅ a : Fin m, Robust.actionValue M t i a v) ≤ ⨅ a : Fin m, Robust.actionValue M t i a w) ∧
    (∀ K : ℝ, (∀ j, |v j - w j| ≤ K) → ∀ i : Fin n,
      |(⨅ a : Fin m, Robust.actionValue M t i a v) - ⨅ a : Fin m, Robust.actionValue M t i a w| ≤ K) ∧
    (∀ K : ℝ, (∀ j, |v j - w j| ≤ K) → ∀ (i : Fin n) (a : Fin m),
      |Robust.actionValue M t i a v - Robust.actionValue M t i a w| ≤ K) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
