-- Prove2me | Theorems.hex_cf.hex_f4.Thm_DynPrincipalAgent_HJB_proposition_4_2_ii_step1
-- name    : DynPrincipalAgent.HJB.proposition_4_2_ii_step1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:18:53.048749+00:00
-- url     : https://prove2.me/theorems/cff4b067-98ed-53e6-a79b-1fb27630ec89
-- title:
--   Proposition 4.2 (ii), Step 1: $u(\theta;t+\delta,x_\delta)-u(\theta;t,x)\le C_0\delta$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, let $\theta\in\Theta$, $t,\delta\ge0$ with $t+\delta\le T$, and let $\underline L^\theta_t<x\le\overline L^\theta_t$. Put $\kappa=\max(\Lambda_1,\Lambda_0)$. Then there is $x_\delta$ with
--   $$
--   0\le x_\delta-x\le(\kappa+\Lambda_0)\,\delta
--   $$
--   such that for every new-hire value $g$,
--   $$
--   u_g(\theta;t+\delta,x_\delta)-u_g(\theta;t,x)\le C_0\,\delta ,
--   $$
--   provided the values at $(t,x)$ are bounded above and the set of values at $(t+\delta,x_\delta)$ is nonempty. Here
--   $$
--   u_g(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^\tau\big[I^h(\theta;s,Z_s)-\eta_s\big]ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big].
--   $$
--
--   This is Step 1 of the proof of Proposition 4.2 (ii) (pp. 23–24): $|x_\delta-x|\le C\delta$ and $u_1(\theta;\delta,x_\delta)-u_1(\theta;0,x)\le C_0\delta$, here at a general starting time $t$ and for a general $g$ (with $g=\bar u_0$ it is $u_1$). The value $x_\delta$ is the utility reached at $t+\delta$ under the deterministic contract (4.19): $\eta^0=I^f(\theta;\cdot,-\kappa)$ up to the barrier-hitting time $\bar t$ and $C_0$ afterwards, with $Z=0$. This contract keeps the utility in $(\underline L^\theta,\overline L^\theta]$ on $[t,t+\delta]$. Every contract started at $(t+\delta,x_\delta)$ is then concatenated with it, and the value drops by at most $\int\eta^0\le C_0\delta$. Combined with (4.2) this gives one direction of (4.3).
--
--   **Formalization Note.** The paper uses $\eta^0=I^f(\theta;\cdot,-\Lambda_1)$. Here the rate is $\kappa=\max(\Lambda_1,\Lambda_0)$, so that $\eta^0$ is bounded below; the Lipschitz bound of $\underline L^\theta$ still keeps the utility above the lower barrier. Since $\sup$ on $\mathbb R$ is a junk value for empty or unbounded sets, those two conditions are stated as hypotheses.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, proof of Proposition 4.2 (ii), Step 1, pp. 23–24 (contract η0 before (4.19)-(4.20); |xδ − x| ≤ Cδ; u1(θ; δ, xδ) − u1(θ; 0, x) ≤ C0 δ).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_ii_step1 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t δ : ℝ≥0}
    (htδ : (t : ℝ) + δ ≤ M.T) {x : ℝ} (hx1 : M.Lund θ t < x) (hx2 : x ≤ M.Lbar θ t) :
    ∃ xδ : ℝ, 0 ≤ xδ - x ∧ xδ - x ≤ (max M.Λ₁ M.Λ₀ + M.Λ₀) * δ ∧
      ∀ g : ℝ → ℝ, BddAbove (M.valSetWith S g θ t x) →
        (M.valSetWith S g θ (t + δ) xδ).Nonempty →
        M.uWith S g θ ((t + δ : ℝ≥0) : ℝ) xδ - M.uWith S g θ t x ≤ M.C₀ * δ := by sorry
end DynPrincipalAgent.HJB
