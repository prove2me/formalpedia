-- Prove2me | Theorems.hex_48.hex_e1.Thm_DynPrincipalAgent_HJB_girsanov_exp_opt
-- name    : DynPrincipalAgent.HJB.girsanov_exp_opt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:54.123533+00:00
-- url     : https://prove2.me/theorems/48e1b177-7658-548e-bca5-5652d3f14422
-- title:
--   Optional stopping for an exponential $Q$-supermartingale
-- statement:
--   Assume the setting and hypotheses of `girsanov_exp_super`: $\alpha$ and $Z$ satisfy the BMO conditions with constants $K_\alpha,K_Z\ge0$; $I$ and $J$ are their Itô integrals from $t$; $Q$ is the Girsanov measure $dQ=\mathcal E_T\,dP$ with $\mathcal E_T=\exp\big(I_T-I_t-\frac12\int_t^T\alpha^2\big)$; $\lambda g\le\frac12\alpha^2-\frac12(\alpha-\lambda Z)^2$ on $[t,T]$; and $g\mathbf 1_{[t,\infty)}$ is progressive with $P$-a.s. integrable paths on $[t,T]$. Assume moreover that almost every path $s\mapsto J_s$ is continuous on $[t,T]$.
--
--   Let $\sigma\le\rho$ be $\mathbb F^t$-stopping times with values in $[t,T]$, so that $\{\sigma\le s\},\{\rho\le s\}\in\mathcal F^t_s$ for every $s$. Let $A\in\mathcal F^t_\sigma$, i.e. $A\cap\{\sigma\le s\}\in\mathcal F^t_s$ for every $s$. Then
--   $$\mathbb E^Q\Big[\mathbf 1_A\exp\Big(-\lambda\big(J_\rho-J_\sigma\big)+\lambda\int_\sigma^\rho g_r\,dr\Big)\Big]\le Q(A).$$
--
--   This is the optional stopping theorem for the nonnegative $Q$-supermartingale $\exp\big(-\lambda(J_s-\int_t^sg)\big)$ at arbitrary stopping times. In the proof of Proposition 6.1 (i) it is applied between consecutive quitting times $\tau_i\le\tau_{i+1}$, where $\mathcal X$ plays the role of $J-\int g$, to bound the $Q$-probability that the agent's forward utility falls by a fixed amount shortly after a hiring time.
--
--   **Formalization Note** Stopping times are $\mathbb R_{\ge0}$-valued functions with the stated measurability. $Q$-expectations are lower Lebesgue integrals against the density $\mathcal E_T$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 6.1 (i), Appendix p. 45 (conditioning on F_{τ_i} for the dynamics of 𝒳 after the hiring time τ_i).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem girsanov_exp_opt {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (α Z g I J : ℝ≥0 → Ω → ℝ) (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hJc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T))
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (hgp : IsStronglyProgressive (S.filt t) (startAt t g))
    (σ ρ : Ω → ℝ≥0) (htσ : ∀ ω, t ≤ σ ω) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρT : ∀ ω, ρ ω ≤ T)
    (hσm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | σ ω ≤ s})
    (hρm : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | ρ ω ≤ s})
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω ≤ s})) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J (ρ ω) ω - J (σ ω) ω) +
        l * ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P := by sorry
end DynPrincipalAgent.HJB
