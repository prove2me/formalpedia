-- Prove2me | Theorems.hex_86.hex_2b.Thm_GMCPBandit_Regret_arm_causal
-- name    : GMCPBandit.Regret.arm_causal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:36:14.00096+00:00
-- url     : https://prove2.me/theorems/862b016c-146b-5e24-9665-110d55e67834
-- title:
--   The G-MCP-Bandit is non-anticipating
-- statement:
--   Run the G-MCP-Bandit with parameters $\theta=(t_0,h,\lambda_{1,0},\lambda_{2,0},a)$, a weighted-Lasso selection rule and a tie-breaking rule on two input streams
--   $$(x_s,\ r_s,\ v_s,\ u_s)_{s\ge1}\quad\text{and}\quad(x'_s,\ r'_s,\ v'_s,\ u'_s)_{s\ge1},$$
--   where $x_s$ is the covariate, $r_s\in\mathbb R^{K}$ the vector of potential rewards, $v_s\in[0,1]$ the exploration coin and $u_s$ the uniformly drawn decision at time $s$. Fix $t\ge0$ and suppose
--   $$x_s=x'_s,\quad v_s=v'_s,\quad u_s=u'_s\ \ (s\le t),\qquad r_s=r'_s\ \ (s<t).$$
--   Then the decision histories computed up to round $t$ coincide: $\pi_s=\pi'_s$ for every $s$. In particular, the decision $\pi_t$ is a function of the covariates, coins and draws up to time $t$ and of the rewards observed before $t$.
--
--   This is the non-anticipation property of the algorithm. It underlies the treatment of the decisions as adapted to the filtration $\mathcal F_t$ in the proof of Proposition 6, (EC.30). It is used to write $\mathbf 1\{\pi_t=k\}$ as a function of the history and of the current covariate, so that the whole-sample score of decision $k$ is a martingale.
--
--   **Formalization Note** The decision history is `armHistory`, computed by recursion on $t$. Its entries beyond $t$ are the initial value and agree trivially.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 14, G-MCP-Bandit algorithm box; p. ec4, proof of Proposition 6, (EC.30) (decisions adapted to F_t)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Non-anticipation** of the G-MCP-Bandit (box, p. 14; used when the proof of Proposition 6 treats
the decisions as `ℱ_t`-adapted, (EC.30)). The decisions played in rounds `1, …, t` depend only on the
covariates, coins and draws up to time `t` and on the rewards strictly before `t`: if two input
sequences agree there, the decision histories up to `t` coincide. -/
theorem arm_causal {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (x x' : ℕ → Fin d → ℝ) (r r' : ℕ → Fin K → ℝ)
    (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (t : ℕ)
    (hx : ∀ s, s ≤ t → x s = x' s) (hr : ∀ s, s + 1 ≤ t → r s = r' s)
    (hv : ∀ s, s ≤ t → v s = v' s) (hu : ∀ s, s ≤ t → u s = u' s) :
    armHistory ν g sel tb θ x r v u t = armHistory ν g sel tb θ x' r' v' u' t := by sorry

end GMCPBandit.Regret
