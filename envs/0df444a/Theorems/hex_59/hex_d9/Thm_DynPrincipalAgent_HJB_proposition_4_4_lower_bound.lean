-- Prove2me | Theorems.hex_59.hex_d9.Thm_DynPrincipalAgent_HJB_proposition_4_4_lower_bound
-- name    : DynPrincipalAgent.HJB.proposition_4_4_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:07:47.420676+00:00
-- url     : https://prove2.me/theorems/59d96b01-cf1e-508c-957b-707c8cb2ace0
-- title:
--   Proposition 4.4 (proof): $u_1(\theta;t,x)\ge-C_0(T-t)$
-- statement:
--   Let Assumption 3.1 hold (which includes Assumptions 2.2 and 2.7), and fix a type $\theta$. Assume moreover that the zero-sensitivity effort $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$; on $[0,T]$ it vanishes identically. Then for every $t\in[0,T)$ and every $x$ with $\underline L^\theta_t<x\le\overline L^\theta_t$,
--   $$u_1(\theta;t,x)\ \ge\ J_1\big(\theta;t,x,\eta^{\theta;t,x},0\big)=-\int_t^T\eta^{\theta;t,x}_s\,ds\ \ge\ -C_0\,(T-t).$$
--   Here $\underline L^\theta_t=R^\theta_t-c^\theta_t$ and $\overline L^\theta_t$ are the lower and upper barriers (3.1), (2.17), and $\eta^{\theta;t,x}$ is the deterministic contract (3.6) of Lemma 3.4.
--
--   This is the second step of the proof of Proposition 4.4. Under the contract of Lemma 3.4 the agent exerts no effort and never quits, so the principal's reward is minus the total payment, and payments never exceed $C_0$. It gives the lower half of the terminal boundary condition $u_1(\theta;T-,x)=0$ in (4.4), namely $\liminf_{t\uparrow T}u_1(\theta;t,x)\ge0$.
--
--   **Formalization Note** $u_1$ is `Model.u1`, the supremum of `valSetWith` with new-hire value $\bar u_0$. The admissibility of a contract asks the Itô integral of the effort $I^h(\theta;s,Z_s)\mathbf 1_{[t,\infty)}(s)$ to exist, which needs progressive measurability on the whole time axis, including $s>T$, where `Model.Ih` is unconstrained. The measurability hypothesis on $s\mapsto I^h(\theta;s,0)$ supplies this; it holds whenever $h$ satisfies the standing assumptions on all of $[0,\infty)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.4, p. 27 ("Next, by using Lemma 3.4, u1(θ; t, x) ≥ J1(θ; t, x, η^{θ;t,x}, 0) = −∫_t^T η^{θ;t,x}_s ds ≥ −C0(T − t)."); contract (3.6), Lemma 3.4, p. 14.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_4_lower_bound {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t < M.T) (x : ℝ) (hx1 : M.Lund θ t < x) (hx2 : x ≤ M.Lbar θ t) :
    -M.C₀ * ((M.T : ℝ) - t) ≤ M.u1 S θ t x := by sorry
end DynPrincipalAgent.HJB
