-- Prove2me | Theorems.hex_ca.hex_c3.Thm_DynPrincipalAgent_HJB_girsanov_exp_opt_grid
-- name    : DynPrincipalAgent.HJB.girsanov_exp_opt_grid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:14:15.870052+00:00
-- url     : https://prove2.me/theorems/cac39787-47f9-5faa-8255-0a3d1acc068c
-- title:
--   Optional stopping on a grid for an exponential $Q$-supermartingale
-- statement:
--   Assume the setting and hypotheses of `girsanov_exp_super`: $\alpha$ and $Z$ satisfy the BMO conditions with constants $K_\alpha,K_Z\ge0$; $I$ and $J$ are their Itô integrals from $t$; $Q$ is the Girsanov measure $dQ=\mathcal E_T\,dP$ with $\mathcal E_T=\exp\big(I_T-I_t-\frac12\int_t^T\alpha^2\big)$; and $\lambda g\le\frac12\alpha^2-\frac12(\alpha-\lambda Z)^2$ on $[t,T]$. Assume moreover that $g\mathbf 1_{[t,\infty)}$ is progressive. Consider the uniform grid
--   $$p_j=t+(T-t)\,\frac jN,\qquad j=0,\dots,N.$$
--   Let $\sigma\le\rho\le N$ be integer-valued random indices such that $\{\sigma=j\},\{\rho=j\}\in\mathcal F^t_{p_j}$ for every $j$; then $p_\sigma\le p_\rho$ are grid-valued stopping times. Let $A$ be an event with $A\cap\{\sigma=j\}\in\mathcal F^t_{p_j}$ for every $j$, i.e. $A\in\mathcal F^t_{p_\sigma}$. Then
--   $$\mathbb E^Q\Big[\mathbf 1_A\exp\Big(-\lambda\big(J_{p_\rho}-J_{p_\sigma}\big)+\lambda\int_{p_\sigma}^{p_\rho}g_r\,dr\Big)\Big]\le Q(A).$$
--
--   This is the optional-stopping form, at grid-valued stopping times, of the $Q$-supermartingale property of $\exp\big(-\lambda(J_s-\int_t^sg)\big)$. In the proof of Proposition 6.1 it is applied between consecutive quitting times $\tau_i\le\tau_{i+1}$ (after discretization), to bound the $Q$-probability that the agent's forward utility falls by a fixed amount immediately after a hiring time.
--
--   **Formalization Note** The grid points are written out as `t + (T - t) * (j / N)` in $\mathbb R_{\ge0}$ (with the convention $j/0=0$); $Q$-expectations are lower Lebesgue integrals against the density $\mathcal E_T$.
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
theorem girsanov_exp_opt_grid {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (α Z g I J : ℝ≥0 → Ω → ℝ) (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (hgp : IsStronglyProgressive (S.filt t) (startAt t g))
    (N : ℕ) (σ ρ : Ω → ℕ) (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρN : ∀ ω, ρ ω ≤ N)
    (hσm : ∀ j : ℕ, MeasurableSet[S.filt t (t + (T - t) * ((j : ℝ≥0) / N))] {ω | σ ω = j})
    (hρm : ∀ j : ℕ, MeasurableSet[S.filt t (t + (T - t) * ((j : ℝ≥0) / N))] {ω | ρ ω = j})
    (A : Set Ω)
    (hA : ∀ j : ℕ, MeasurableSet[S.filt t (t + (T - t) * ((j : ℝ≥0) / N))] (A ∩ {ω | σ ω = j})) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J (t + (T - t) * ((ρ ω : ℝ≥0) / N)) ω -
          J (t + (T - t) * ((σ ω : ℝ≥0) / N)) ω) +
        l * ∫ r in Icc ((t + (T - t) * ((σ ω : ℝ≥0) / N) : ℝ≥0) : ℝ)
          (t + (T - t) * ((ρ ω : ℝ≥0) / N) : ℝ≥0), g r.toNNReal ω)) ∂S.P ≤
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P := by sorry
end DynPrincipalAgent.HJB
