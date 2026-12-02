-- Prove2me | Theorems.hex_6d.hex_d6.Thm_DynPrincipalAgent_HJB_principal_reward_bound
-- name    : DynPrincipalAgent.HJB.principal_reward_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:33:58.77924+00:00
-- url     : https://prove2.me/theorems/6dd65ec5-ecc4-59b2-b2d1-5016c902642f
-- title:
--   Lemma 3.6 estimate: $\mathbb E^{\theta,Z}\int_t^T|I^h-\eta|\le C\sqrt{T-t}\,(\overline L^\theta_t-x+T-t-x)^{1/2}$
-- statement:
--   Let Assumption 2.2 hold. There is a constant $C>0$, depending only on $T$, $C_0$ and $\Lambda_0$, with the following property. Let $\theta$ be a type, $t<T$, $x\le\overline L^\theta_t$, and $(\eta,Z)\in\mathcal A^\theta_{t,x}$. Let $\mathbb P^{\theta,Z}$ be the Girsanov measure of the agent's optimal effort $\alpha_s=I^h(\theta;s,Z_s)$ on $[t,T]$. Then
--   $$\mathbb E^{\theta,Z}\Big[\int_t^T\big|I^h(\theta;s,Z_s)-\eta_s\big|\,ds\Big]\;\le\;C\sqrt{T-t}\,\Big(\overline L^\theta_t-x+T-t-x\Big)^{1/2}.$$
--
--   This is the estimate at the start of the proof of Lemma 3.6. With $x=R^\theta_t$ it gives
--   $$|J_P(\theta;t,\eta)|\le C\sqrt{T-t}\,\big(\overline L^\theta_t-R^\theta_t+T-t-R^\theta_t\big)^{1/2},$$
--   which shows that $V^P_0$, and hence $u_0$, is bounded and that $u_0(t)\to-c^P_T$ as $t\uparrow T$. It follows from the energy estimates (2.20) of Lemma 2.5 by the Cauchy–Schwarz inequality.
--
--   **Formalization Note** The expectation is a lower Lebesgue integral of $|I^h-\eta|$ with respect to $\mathbb P^{\theta,Z}$, built from a version $I$ of the Itô integral of $\alpha\mathbf 1_{[t,\infty)}$, exactly as in `lemma_2_5`. The constant is quantified before the model, as in `lemma_2_5`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, proof of Lemma 3.6, p. 42 ("By (2.19) we have |J^P(θ;t,η)| ≤ E^{θ,Z}[∫_t^T (C|Z_s| + |η_s|) ds] ≤ C√(T−t) (E^{θ,Z}[∫_t^T (|Z_s|² + |η_s|²) ds])^{1/2} ≤ C√(T−t) [L̄^θ_t − R^θ_t + T − t − R^θ_t]^{1/2}"), using Lemma 2.5, eq. (2.20), p. 10.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem principal_reward_bound (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
            ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * Real.sqrt (((M.T : ℝ) - t) *
              (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) := by sorry
end DynPrincipalAgent.HJB
