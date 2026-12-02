-- Prove2me | Theorems.hex_ce.hex_6c.Thm_DynPrincipalAgent_HJB_theorem_7_1_reward_integrable
-- name    : DynPrincipalAgent.HJB.theorem_7_1_reward_integrable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:37:28.410052+00:00
-- url     : https://prove2.me/theorems/ce6c4254-cdde-5a97-882f-7dddb3a77d90
-- title:
--   Committed reward $\int_t^T(I^h(\theta;s,Z_s)-\eta_s)ds$ is $\mathbb P^{\theta,Z}$-integrable
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, $0\le t<T$ and $x\le\overline L^\theta_t$. For every committed contract $(\eta,Z)\in\mathcal A^\theta_{t,x}$ and every version $I$ of the Itô integral $\int_t^\cdot I^h(\theta;s,Z_s)\,dB_s$ defining $\mathbb P^{\theta,Z}$, the principal's reward
--   $$
--   \omega\ \longmapsto\ \int_t^T\big(I^h(\theta;s,Z_s(\omega))-\eta_s(\omega)\big)\,ds
--   $$
--   is integrable under $\mathbb P^{\theta,Z}$.
--
--   This makes $J_P(\theta;t,\eta)=\mathbb E^{\mathbb P^{\theta,Z}}\big[\int_t^T(I^h(\theta;s,Z_s)-\eta_s)ds\big]$ in (2.22) and (7.1) a genuine (finite) expectation. It follows from the bound on $\mathbb E^{\mathbb P^{\theta,Z}}\int_t^T|I^h(\theta;s,Z_s)-\eta_s|\,ds$ behind (2.20), together with joint measurability of the integrand.
--
--   **Formalization Note** Measurability uses the progressive measurability of $\eta$ and $Z$ and the joint measurability of $(s,z)\mapsto I^h(\theta;s,z)$ on $[0,T]\times\mathbb R$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.20) p. 10 and (2.22) p. 11: J_P(θ; t, η) := E^{P^{θ,Z}}[∫_t^T [I_h(θ; s, Z_s) − η_s] ds], well defined by the estimate (2.20); also (7.1), p. 34.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_reward_integrable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (ht : t < M.T) (x : ℝ) (hx : x ≤ M.Lbar θ t) (η Z : ℝ≥0 → Ω → ℝ)
    (hA : M.InA S θ t x η Z) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I) :
    Integrable (fun ω => ∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
      (M.girsanov S t (M.alpha (fun _ _ => θ) Z) I) := by sorry
end DynPrincipalAgent.HJB
