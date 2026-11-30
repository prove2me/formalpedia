-- Prove2me | Theorems.hex_b7.hex_19.Thm_RobustOpt2009_RobustMDP_RobustDP_saddle_value
-- name    : RobustOpt2009.RobustMDP.RobustDP.saddle_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:16.356263+00:00
-- url     : https://prove2.me/theorems/b719e992-681d-575e-aac4-3645c0b68fe7
-- title:
--   Robust DP: min–max = max–min = $q^\top v_t$ (saddle point)
-- statement:
--   This is the saddle-point form of the robust dynamic programming theorem, stated at every stage and for every nonnegative initial weighting.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. Each transition row $p_t(i,a)$ ranges over a nonempty closed uncertainty set $\mathcal P_t(i,a)$ contained in the probability simplex. Let $v_t$ be the robust Bellman recursion (13.3.1): $v_N$ is the terminal cost and
--
--   $$
--   v_t(i)=\min_{a}\Big(c_t(i,a)+\max_{p\in\mathcal P_t(i,a)}\sum_j p_j\,v_{t+1}(j)\Big),\qquad t<N .
--   $$
--
--   For a control policy $u$ and an admissible nature policy $P$, write $C_t(u,P;q)$ for the expected cost accumulated from stage $t$ through $N$ when the state at stage $t$ is distributed according to the weighting $q$. Write $\overline C_t(u;q)=\sup_P C_t(u,P;q)$ for the worst-case cost of $u$.
--
--   **Theorem.** Fix a stage $t$ and a weighting $q\in\mathbb R^n$ with $q\ge0$. Then:
--
--   1. The minimum of $\overline C_t(u;q)$ over control policies $u$ exists and equals $q^{\top}v_t$.
--   2. The maximum of $\inf_u C_t(u,P;q)$ over admissible nature policies $P$ exists and equals $q^{\top}v_t$.
--
--   In other words,
--
--   $$
--   \min_u\max_P C_t(u,P;q)=\max_P\min_u C_t(u,P;q)=\sum_i q_i\,v_t(i).
--   $$
--
--   So the robust control problem is a game with a value, and the robust Bellman values give that value. The greedy controls of (13.3.2) are optimal for the controller, and the worst-case rows of (13.3.3) are optimal for nature.
--
--   **Formalization Note.** The model, policies and cost functionals are the ones in `Definitions.Def_RobustOpt2009_RobustMDP_Robust`. The worst-case cost is the supremum `Robust.worstCost`. Stages $t>N$ are allowed; there all quantities reduce to the terminal cost.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3, Theorem 13.3.1 (recursion (13.3.1), optimal policies (13.3.2), worst-case nature (13.3.3)), p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem saddle_value {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (t : ℕ) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.worstCost M u t q)
      (∑ i, q i * Robust.robustValue M t i) ∧
    IsGreatest (Set.range fun P : Robust.Nature M =>
      sInf (Set.range fun u : Robust.Control n m N => Robust.costFrom M.toData u P.val t q))
      (∑ i, q i * Robust.robustValue M t i) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
