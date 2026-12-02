-- Prove2me | Theorems.hex_91.hex_cc.Thm_DynPrincipalAgent_HJB_proposition_5_2_self_enforcing_no_quit
-- name    : DynPrincipalAgent.HJB.proposition_5_2_self_enforcing_no_quit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:02:48.853245+00:00
-- url     : https://prove2.me/theorems/91cc2038-ed7f-5fe8-b138-f4aaf6fa23a3
-- title:
--   Proposition 5.2 (proof): self-enforcing contracts are never quit
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7), fix a type $\theta$, a time $t\in[0,T]$ and any function $g$ (the value of a new hire). Let $v=J_P(\theta;t,\eta)$ be the principal's reward from a self-enforcing contract: $(\eta,Z)\in\mathcal A^\theta_{t,x}$ for some starting point $x$, and the agent's continuation utility stays above the reservation,
--   $$\mathcal X^{\theta;t,x,\eta,Z}_s\ge R^\theta_s\qquad\text{for all }s\in[t,T],\ \text{a.s.}$$
--   Then the following hold.
--
--   1. $x\ge R^\theta_t$.
--   2. The agent never quits: the quitting time $\tau=\inf\{s\ge t:\mathcal X_s=\underline L^\theta_s\}\wedge T$ equals $T$ almost surely.
--   3. Consequently $v$ is also a value of the problem with quitting:
--   $$v=\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big(I^h(\theta;s,Z_s)-\eta_s\big)ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big].$$
--
--   This is the first step of the proof of Proposition 5.2 ("by setting $\tau=T$ … $\tau^{\theta;t,\eta}=T$"). It shows that every self-enforcing contract is an admissible contract in the problems (3.9) and (5.1), which yields $V^P_1\ge V^P_0$ and, recursively, the monotonicity of $u_n$ in $n$. Item 2 uses $\underline L^\theta_s=R^\theta_s-c^\theta_s<R^\theta_s$, since $c^\theta_s\ge1/\Lambda_0>0$.
--
--   **Formalization Note** The self-enforcing values are `valSet0` (in the forward form of Remark 7.3) and the quitting values are `valSetWith g`. Item 3 is stated as membership of $v$ in `valSetWith S g θ t x`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 5.2, p. 28 ("by setting τ = T in (3.2) we have V^A_1(θ; t, η) ≥ Y^{θ;η}_t ≥ R^θ_t ... τ^{θ;t,η} = T. Then by (2.25) and (3.8) we see that V^P_1(θ; t) ≥ J_P(θ; t, η)"); quitting time (3.9); L̲ from (3.1).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_5_2_self_enforcing_no_quit {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (θ : Θ) (t : ℝ≥0) (ht : t ≤ M.T) (v : ℝ) (hv : v ∈ M.valSet0 S θ t) :
    ∃ x : ℝ, M.R θ t ≤ x ∧ v ∈ M.valSetWith S g θ t x := by sorry
end DynPrincipalAgent.HJB
