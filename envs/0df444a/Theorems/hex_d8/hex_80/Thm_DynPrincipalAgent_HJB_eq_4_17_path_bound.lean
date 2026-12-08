-- Prove2me | Theorems.hex_d8.hex_80.Thm_DynPrincipalAgent_HJB_eq_4_17_path_bound
-- name    : DynPrincipalAgent.HJB.eq_4_17_path_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:56:25.997949+00:00
-- url     : https://prove2.me/theorems/d880966c-e3a0-524a-82cb-f348b6d6bc2e
-- title:
--   Pathwise inequality behind (4.17): $\Lambda_0^{-1}\mathbf 1_{\{\tau<T\}}+\int_t^\tau Z\,dB^{\theta,Z}\le\overline L^\theta_t-x$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, a time $t\le T$, and a contract $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with $J$ the continuous version of $\int Z\mathbf 1_{[t,T]}\,dB$. Let $X$ be the forward process (2.14), and let
--
--   $$
--   \tau=\inf\{s\ge t:X_s=\underline L^\theta_s\}\wedge T
--   $$
--
--   be the agent's quitting time. Let $\alpha_r=I^h(\theta;r,Z_r)$ be the agent's optimal effort. Then almost surely
--
--   $$
--   \frac1{\Lambda_0}\mathbf 1_{\{\tau<T\}}+\Big(\int_t^\tau Z_r\,dB_r-\int_t^\tau\alpha_rZ_r\,dr\Big)\le\overline L^\theta_t-x .
--   $$
--
--   Under $\mathbb P^{\theta,Z}$ the bracket is the stochastic integral $\int_t^\tau Z\,dB^{\theta,Z}$. Thus this is the pathwise form of the display preceding (4.17) in the proof of Proposition 4.2 (i). It rests on three facts:
--
--   1. $\overline L^\theta_\tau-X_\tau\ge 1/\Lambda_0$ on $\{\tau<T\}$, by Assumption 3.1 (i);
--   2. $X_T=\overline L^\theta_T=0$;
--   3. the drift $f(\theta;r,C_0)-f(\theta;r,\eta_r)-\tilde H(\theta;r,Z_r)$ is nonnegative.
--
--   Taking $\mathbb P^{\theta,Z}$-expectations, with optional stopping, gives $\mathbb P^{\theta,Z}(\tau<T)\le\Lambda_0(\overline L^\theta_t-x)$.
--
--   **Formalization Note.** $\tau$ is the platform's `hitTime`, and the stochastic integral is $J_\tau-J_t$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4.2, proof of Proposition 4.2 (i), the display preceding (4.17), p. 22 (X_τ = L_τ 1{τ<T}, X_T = Lbar_T = 0, Assumption 3.1 (i)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_17_path_bound {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type}
    [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t : ℝ≥0)
    (htT : t ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J) :
    ∀ᵐ ω ∂S.P, (if M.hitTime θ t x η Z J ω < M.T then 1 / M.Λ₀ else 0) +
      (J (M.hitTime θ t x η Z J ω) ω - J t ω - ∫ r in Icc (t : ℝ) (M.hitTime θ t x η Z J ω),
        M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) ≤ M.Lbar θ t - x := by sorry
end DynPrincipalAgent.HJB
