-- Prove2me | Theorems.hex_b9.hex_cc.Thm_DynPrincipalAgent_HJB_proposition_6_2_terminal
-- name    : DynPrincipalAgent.HJB.proposition_6_2_terminal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:42:09.241625+00:00
-- url     : https://prove2.me/theorems/b9cc0b22-94b7-5c4c-b31d-34ed2c1933e3
-- title:
--   Proposition 6.2 (iii): $\bar u_\infty(T)=-c^P_T$
-- statement:
--   For the principal's value with unlimited quitting (6.1), $u_\infty(\theta;t,x)=\sup J_\infty(t,x,\eta,Z,\zeta)$, and the new-hire value (6.5),
--   $$\bar u_\infty(t)=\sup_{\theta\in\Theta}u_\infty(\theta;t,R^\theta_t)-c^P_t,$$
--   we have at the horizon
--   $$u_\infty(\theta;T,x)=0\quad\text{for every }\theta,x,\qquad \bar u_\infty(T)=-c^P_T .$$
--
--   This is the terminal-value part of Proposition 6.2 (iii) ("$u_\infty$ is bounded and uniformly continuous on $[0,T]$ with $u_\infty(T)=-c^P_T$"). A contract that starts at the horizon has no time left to run. Every quitting time $\tau_i$ in (5.8) equals $T$, so no quitting cost is paid, and the running reward is an integral over the degenerate interval $[T,T]$.
--
--   **Formalization Note** $u_\infty$ is `Model.uInf` (the supremum of `valSetInf`) and $\bar u_\infty$ is `Model.uInfBar`. The supremum of an empty set is $0$ in Lean, so the identities hold whether or not admissible contracts exist at $T$. No standing assumptions are needed.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 6.2 (iii), p. 31 ("u∞ is bounded and uniformly continuous on [0, T] with u∞(T) = −c^P_T"); definitions (5.8), (6.1), (6.5).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_6_2_terminal {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    (∀ (θ : Θ) (x : ℝ), M.uInf S θ M.T x = 0) ∧ M.uInfBar S M.T = -M.cP M.T := by sorry
end DynPrincipalAgent.HJB
