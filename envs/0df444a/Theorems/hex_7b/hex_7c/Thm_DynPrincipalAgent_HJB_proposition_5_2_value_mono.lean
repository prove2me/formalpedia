-- Prove2me | Theorems.hex_7b.hex_7c.Thm_DynPrincipalAgent_HJB_proposition_5_2_value_mono
-- name    : DynPrincipalAgent.HJB.proposition_5_2_value_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:09:45.592244+00:00
-- url     : https://prove2.me/theorems/7b7c2882-8e04-53c4-a3fa-fc1ffa2a7929
-- title:
--   Prop. 5.2 (proof): the one-quit value is monotone in the new-hire value, $g\le g'\Rightarrow u_g\le u_{g'}$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$. For a new-hire value $g:[0,T)\to\mathbb R$, let
--   $$
--   u_g(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big],\qquad \tau=\tau^{\theta;t,x,\eta,Z},
--   $$
--   be the principal's value when the agent may quit once and is then replaced at value $g$. Thus $u_1=u_g$ with $g=\bar u_0$ in (3.9), and $u_n=u_g$ with $g=\bar u_{n-1}$ in (5.1). Let $g,g'$ satisfy
--
--   1. $g(s)\le g'(s)$ for $0\le s<T$;
--   2. $g'-g$ is Borel measurable and bounded.
--
--   Then for $0\le t<T$ and every $x$ for which the value set of $u_g(\theta;t,x)$ is nonempty and that of $u_{g'}(\theta;t,x)$ is bounded above,
--   $$
--   u_g(\theta;t,x)\ \le\ u_{g'}(\theta;t,x).
--   $$
--
--   This is the step of the proof of Proposition 5.2 by which $\bar u_1\ge\bar u_0$ gives $u_2\ge u_1$, and recursively $u_{n+1}\ge u_n$. A better outside option for the principal at the agent's quitting time can only increase her value.
--
--   **Formalization Note** $u_g$ is `Model.uWith` (the supremum of `valSetWith`). Each value in the set is recorded only when it is a genuine expectation, so comparing values needs the quitting time to be a random variable. This is proved from the a.s. continuity of the forward utility and of the barrier. The nonemptiness and boundedness hypotheses exclude the convention $\sup\emptyset=0$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 5.2, p. 28: "Now by (4.1), (3.8), and (5.2) we see that u2 ≥ u1. Then by (5.2) again we may prove recursively that un is increasing in n"; u1 from (3.9), p. 16, u_n from (5.1), p. 27.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_5_2_value_mono {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g g' : ℝ → ℝ) (hgg : ∀ s : ℝ, 0 ≤ s → s < M.T → g s ≤ g' s)
    (hdm : Measurable fun s => g' s - g s) (K : ℝ) (hK : ∀ s : ℝ, |g' s - g s| ≤ K)
    (t : ℝ) (htT : t < M.T) (x : ℝ)
    (hne : (M.valSetWith S g θ t.toNNReal x).Nonempty)
    (hbdd : BddAbove (M.valSetWith S g' θ t.toNNReal x)) :
    M.uWith S g θ t x ≤ M.uWith S g' θ t x := by sorry
end DynPrincipalAgent.HJB
