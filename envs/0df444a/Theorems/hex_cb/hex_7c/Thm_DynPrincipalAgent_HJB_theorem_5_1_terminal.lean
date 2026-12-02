-- Prove2me | Theorems.hex_cb.hex_7c.Thm_DynPrincipalAgent_HJB_theorem_5_1_terminal
-- name    : DynPrincipalAgent.HJB.theorem_5_1_terminal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:30:38.304952+00:00
-- url     : https://prove2.me/theorems/cb7c9961-5469-54d9-9188-1b7f1bdbbf4c
-- title:
--   Theorem 5.1 (i): $\bar u_n(T)=-c^P_T$
-- statement:
--   For the recursively defined values (3.7), (5.1),
--   $$\bar u_0(t)=\sup_{\theta\in\Theta}V^P_0(\theta;t)-c^P_t,\qquad u_n(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big(I^h(\theta;s,Z_s)-\eta_s\big)ds+\bar u_{n-1}(\tau)\mathbf 1_{\{\tau<T\}}\Big],\qquad \bar u_n(t)=\sup_{\theta\in\Theta}u_n(\theta;t,R^\theta_t)-c^P_t,$$
--   the following hold at the horizon $T$:
--   $$\bar u_n(T)=-c^P_T\quad\text{for every }n\ge0,\qquad u_n(\theta;T,x)=0\quad\text{for every }n,\ \theta,\ x .$$
--
--   This is the terminal-value part of Theorem 5.1 (i) (and of Lemma 3.6 for $n=0$). A contract that starts at the horizon has no time left to run: the running reward is an integral over the degenerate interval $[T,T]$, and the quitting time equals $T$, so no new hire takes place. Only the hiring cost $c^P_T$ remains in $\bar u_n(T)$.
--
--   **Formalization Note** $\bar u_n$ is `Model.ubarN` and $u_n$ is `Model.uN`, i.e. `uWith (ubarN (n-1))`; by natural-number subtraction `Model.uN 0` coincides with `Model.uN 1` $=u_1$. The supremum of an empty set is $0$ in Lean, so the identities hold whether or not admissible contracts exist at $T$. No standing assumptions are needed.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 5.1 (i), p. 28 ("un is bounded and uniformly continuous on [0, T] ... and un(T) = −c^P_T"); Lemma 3.6, p. 15 (u0(T) = −c^P_T); definitions (3.7), (5.1).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_5_1_terminal {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    (∀ n : ℕ, M.ubarN S n M.T = -M.cP M.T) ∧
    (∀ n : ℕ, ∀ θ : Θ, ∀ x : ℝ, M.uN S n θ M.T x = 0) := by sorry
end DynPrincipalAgent.HJB
