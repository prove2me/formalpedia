-- Prove2me | Theorems.hex_cb.hex_72.Thm_DynPrincipalAgent_HJB_eq_2_20_path_bound_from
-- name    : DynPrincipalAgent.HJB.eq_2_20_path_bound_from
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:20:53.984262+00:00
-- url     : https://prove2.me/theorems/cb72b46b-1cc3-5c7c-a845-f151499efc5f
-- title:
--   Pathwise (2.20) from time $u$: $\int_u^T(|Z|^2+C_0-\eta)\le C[(\overline L_u-X_u)-(N_T-N_u)]$
-- statement:
--   Let Assumption 2.2 hold, $t\le T$, and $(\eta,Z)\in\mathcal A^\theta_{t,x}$ with state process $X=\mathcal X^{\theta;t,x,\eta,Z}$ (so $X_T=0$). Write $\alpha_r=I^h(\theta;r,Z_r)$ and
--
--   $$
--   N_u=\int_t^u Z_r\,dB_r-\int_t^u\alpha_rZ_r\,dr=\int_t^u Z_r\,dB^{\theta,Z}_r ,
--   $$
--
--   the stochastic integral against the Girsanov Brownian motion. Then almost surely, for every $u\in[t,T]$, the function $r\mapsto |Z_r|^2+C_0-\eta_r$ is integrable on $[u,T]$ and
--
--   $$
--   \int_u^T\big(|Z_r|^2+C_0-\eta_r\big)\,dr\le(2\Lambda_0^3+\Lambda_0)\Big[\big(\overline L^\theta_u-X_u\big)-\big(N_T-N_u\big)\Big].
--   $$
--
--   This is the pathwise inequality behind the first estimate of Lemma 2.5, (2.19)-(2.20), written from an arbitrary intermediate time $u$: taking conditional $\mathbb P^{\theta,Z}$-expectations removes the martingale increment $N_T-N_u$ and gives $\mathbb E^{\theta,Z}_u[\int_u^T(|Z|^2+C_0-\eta)\,dr]\le C(\overline L^\theta_u-X_u)$. In Proposition 4.2 (i) it is applied at the random time $\hat\tau$ where $\overline L^\theta_{\hat\tau}-X_{\hat\tau}=\delta$.
--
--   **Formalization Note.** $J$ is the fixed continuous version of $\int Z\,dB$ carried by `InAWith`, and $X$ is the platform's `fwd`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 2.5, (2.19)-(2.20), p. 9, proof in Appendix p. 38-39; used from the random time τ̂ in the proof of Proposition 4.2 (i), p. 22 (estimate of I_1).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_2_20_path_bound_from {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (S : Setting Ω) (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ)
    (hA : M.InAWith S θ t x η Z J) :
    ∀ᵐ ω ∂S.P, ∀ u : ℝ≥0, t ≤ u → u ≤ M.T →
      IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
        (Icc (u : ℝ) M.T) ∧
      ∫ r in Icc (u : ℝ) M.T, ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ≤
        (2 * M.Λ₀ ^ 3 + M.Λ₀) * ((M.Lbar θ u - M.fwd θ t x η Z J u ω) -
          ((J M.T ω - J t ω - ∫ r in Icc (t : ℝ) M.T,
              M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) -
           (J u ω - J t ω - ∫ r in Icc (t : ℝ) u,
              M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω))) := by sorry
end DynPrincipalAgent.HJB
