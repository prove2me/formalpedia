-- Prove2me | Theorems.hex_ae.hex_43.Thm_DynPrincipalAgent_HJB_eq_2_24
-- name    : DynPrincipalAgent.HJB.eq_2_24
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:23:01.982375+00:00
-- url     : https://prove2.me/theorems/ae43bbf1-0098-5b0f-888c-7e6b4891d97f
-- title:
--   (2.24): $V^P_0(\theta;t)\ge J_P(\theta;t,C_0)=-C_0(T-t)$
-- statement:
--   Let Assumptions 2.2 and 2.7 hold and fix a type $\theta$. Assume moreover that the zero-sensitivity effort $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$; on $[0,T]$ it vanishes identically. Then for every $t\in[0,T)$ the constant payment $\eta\equiv C_0$ is a self-enforcing contract on $[t,T]$ with reward $J_P(\theta;t,C_0)=-C_0(T-t)$. Consequently the set of self-enforcing rewards is nonempty and
--   $$V^P_0(\theta;t)\ \ge\ J_P(\theta;t,C_0)=-C_0\,(T-t).$$
--
--   This is (2.24) on the interval $[t,T]$: "by (2.18) it is clear that $\eta\equiv C_0$ satisfies the constraints and thus $V^P_0(\theta;0)\ge J_P(\theta;0,C_0)=-C_0(T-t)$". Under $\eta\equiv C_0$ the agent's continuation utility is the upper barrier $\overline L^\theta_s=\int_s^Tf(\theta;r,C_0)\,dr$, which dominates the reservation $R^\theta_s$ by Assumption 2.7(i). The agent exerts no effort, so the principal earns $-C_0$ per unit of time. It provides the nonemptiness half of Proposition 2.8.
--
--   **Formalization Note** The self-enforcing rewards are `valSet0` (forward form of Remark 7.3); the contract is $x=\overline L^\theta_t$, $\eta\equiv C_0$, $Z\equiv0$. The measurability hypothesis makes the zero effort $I^h(\theta;s,0)\mathbf 1_{[t,\infty)}(s)$ progressively measurable on the whole time axis, including $s>T$, where `Model.Ih` is unconstrained; it holds whenever $h$ satisfies Assumption 2.2 on all of $[0,\infty)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.24), p. 11 ("By (2.18) it is clear that η ≡ C0 satisfies the constraints and thus V^{S,P}_0(θ; 0) ≥ V^P_0(θ; 0) ≥ J_P(θ; 0, C0) = −C0(T − t)"); V^P_0(θ; t) from (2.25), p. 12; Assumption 2.7, p. 11.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_2_24 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hA22 : M.A22) (h27 : M.A27) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T) :
    -M.C₀ * ((M.T : ℝ) - t) ∈ M.valSet0 S θ t.toNNReal ∧
      -M.C₀ * ((M.T : ℝ) - t) ≤ M.V0P S θ t := by sorry
end DynPrincipalAgent.HJB
