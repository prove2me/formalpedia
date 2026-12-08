-- Prove2me | Theorems.hex_76.hex_b4.Thm_DynPrincipalAgent_HJB_proposition_4_1_value_decreasing
-- name    : DynPrincipalAgent.HJB.proposition_4_1_value_decreasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:45:02.174289+00:00
-- url     : https://prove2.me/theorems/76b4dbbd-39ce-567f-894d-eb36321cb859
-- title:
--   Proposition 4.1: the one-quit value $u_1(\theta;t,x)$ is decreasing in $x$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$. For a new-hire value $g$, let
--   $$
--   u_g(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big],\qquad \tau=\tau^{\theta;t,x,\eta,Z},
--   $$
--   be the principal's value when the agent, promised utility $x$ at time $t$, may quit at the first time $\tau$ his forward utility $\mathcal X^{\theta;t,x,\eta,Z}$ reaches the lower barrier $\underline L^\theta$. When $g=\bar u_0$ this is the value $u_1(\theta;t,x)$ of (3.9). Assume that
--
--   1. $g$ is Borel measurable and bounded, $|g|\le K$;
--   2. $0\le t<T$, $\underline L^\theta_t<x$ and $\delta>0$;
--   3. (a priori estimate, cf. (2.20)) for every $(\eta,Z)\in\mathcal A^\theta_{t,x+\delta}$, $\ \mathbb E^{\theta,Z}\big[\int_t^T|Z_s|\,ds\big]<\infty$;
--   4. the value set of $u_g(\theta;t,x+\delta)$ is nonempty and that of $u_g(\theta;t,x)$ is bounded above.
--
--   Then
--   $$
--   u_g(\theta;t,x+\delta)\ \le\ u_g(\theta;t,x).
--   $$
--
--   In other words, the value $u_1(\theta;t,\cdot)$ is decreasing in the promised utility $x\in(\underline L^\theta_t,\overline L^\theta_t]$. This is the monotonicity statement of Proposition 4.1. Together with Proposition 3.8 it gives $V^P_1(\theta;t)=u_1(\theta;t,R^\theta_t)$ (4.1).
--
--   The proof follows the paper. Given $(\eta,Z)\in\mathcal A^\theta_{t,x+\delta}$, the modified payment (4.11), $\eta^n_s=I^f(\theta;s,f(\theta;s,\eta_s)-n)$ on $[t,t+\delta/n)$ and $\eta^n=\eta$ afterwards, satisfies $(\eta^n,Z)\in\mathcal A^\theta_{t,x}$. By (4.12) the two quitting times coincide unless the agent quits before $t+\delta/n$. The probability of that event tends to $0$, and the loss on it is dominated by $2\int_t^T|I^h(\theta;s,Z_s)-\eta_s|\,ds+2K$, which is integrable.
--
--   **Formalization Note** $u_g$ is `Model.uWith`, the supremum of `valSetWith`; values are recorded only when they are genuine expectations. The paper obtains the integrability of $\int_t^T|Z_s|\,ds$ under $\mathbb P^{\theta,Z}$ from the a priori estimate (2.20). That step requires Girsanov's theorem for $B^{\theta,Z}$, so it is taken here as hypothesis 3. Hypothesis 4 excludes the convention $\sup\emptyset=0$. With the modified contract kept equal to $\eta$ after $t+\delta/n$, no continuation contract after the quitting time is needed: the payoff only depends on the contract up to that time.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 4.1, p. 17 ("the value function u1(θ; t, x) is decreasing in x ∈ (L_t, Lbar_t]"), proof pp. 19-21, construction (4.10)-(4.12); a priori estimate (2.20), p. 10; u1 from (3.9), p. 16.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_1_value_decreasing {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (hgm : Measurable g) (K : ℝ) (hK : ∀ s, |g s| ≤ K)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T) (x δ : ℝ) (hx : M.Lund θ t < x) (hδ : 0 < δ)
    (hZQ : ∀ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t.toNNReal (x + δ) η Z J →
      IsItoIntegral (S.filt t.toNNReal) S.P M.T S.B
        (startAt t.toNNReal (M.alpha (fun _ _ => θ) Z)) I →
      Integrable (fun ω => ∫ r in Icc t M.T, |Z r.toNNReal ω|)
        (M.girsanov S t.toNNReal (M.alpha (fun _ _ => θ) Z) I))
    (hne : (M.valSetWith S g θ t.toNNReal (x + δ)).Nonempty)
    (hbdd : BddAbove (M.valSetWith S g θ t.toNNReal x)) :
    M.uWith S g θ t (x + δ) ≤ M.uWith S g θ t x := by sorry
end DynPrincipalAgent.HJB
