-- Prove2me | Theorems.hex_73.hex_46.Thm_DynPrincipalAgent_HJB_girsanov_quit_bound_ae
-- name    : DynPrincipalAgent.HJB.girsanov_quit_bound_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:39:43.504159+00:00
-- url     : https://prove2.me/theorems/7346e0ab-066a-528a-83f5-b4f0065fb38d
-- title:
--   Quitting bound after a drop of a $Q$-exponential supermartingale (a.s. drop)
-- statement:
--   Assume the hypotheses of `girsanov_exp_opt`. $\alpha$ and $Z$ satisfy the BMO conditions; $I$ and $J$ are their Itô integrals from $t$, and almost every path of $J$ is continuous on $[t,T]$. $Q$ is the Girsanov measure $dQ=\mathcal E_T\,dP$ with $\mathcal E_T=\exp\big(I_T-I_t-\frac12\int_t^T\alpha^2\big)$. $g\mathbf 1_{[t,\infty)}$ is progressive with a.s. integrable paths, and $\lambda g\le\frac12\alpha^2-\frac12(\alpha-\lambda Z)^2$ on $[t,T]$ for some $\lambda\ge0$. Put
--   $$W_s=J_s-\int_t^sg_r\,dr .$$
--   Let $t\le\sigma\le\rho\le T$ be $\mathbb F^t$-stopping times and $A\in\mathcal F^t_\sigma$. Let $\kappa>0$ and $\Lambda\in\mathbb R$, and suppose that $P$-almost surely on $A\cap\{\rho<T\}$ the process $W$ has dropped by at least $\kappa$, up to a linear allowance:
--   $$W_\rho-W_\sigma\le-\kappa+\Lambda(\rho-\sigma).$$
--   Then
--   $$Q(A)\le Q\big(A\cap\{\rho=T\}\big)+e^{-\lambda\kappa/2}\,Q(A)+\frac{2\Lambda}{\kappa}\,\mathbb E^Q\big[\mathbf 1_A(\rho-\sigma)\big].$$
--
--   This is the one-agent estimate in the proof of Proposition 6.1 (i) (Appendix, p. 45), in exponential form. Take $\sigma=\tau_i$, $\rho=\tau_{i+1}$ and $A=\{\tau_i<T\}$. At a rehiring time the forward utility $\mathcal X$ starts at $R^{\zeta_{\tau_i}}_{\tau_i}$, which exceeds the barrier $\underline L^{\zeta_{\tau_i}}_{\tau_i}$ by at least $1/\Lambda_0$. An agent who quits before $T$ has $\mathcal X$ fallen to the barrier, which moves at most at rate $\Lambda_1$. So $\kappa=1/\Lambda_0$ and $\Lambda=\Lambda_1$, and since $Q(A)\le1$ the estimate gives $(1-e^{-\lambda\kappa/2})\,Q(\tau_i<T)\le Q(\tau_i<T,\tau_{i+1}=T)+\frac{2\Lambda}{\kappa}\mathbb E^Q[\tau_{i+1}-\tau_i]$. Compared with the source's argument, the boundedness of $\mathcal X$ is replaced by the exponential supermartingale $e^{-\lambda W}$.
--
--   This almost-sure version is the one needed for the quitting sequence (5.8), whose defining properties hold only almost surely.
--
--   **Formalization Note** $Q$ is `S.P.withDensity` of $\mathcal E_T$; $\rho-\sigma$ in the last term is truncated subtraction in $[0,\infty]$; stopping times are $\mathbb R_{\ge0}$-valued with the stated measurability.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 6.1 (i), Appendix p. 45 (the bound (1/Λ0) P(τ_i<T) ≤ C E[τ_{i+1}−τ_i + 1{τ_{i+1}=T>τ_i}]).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem girsanov_quit_bound_ae {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T) (α Z g I J : ℝ≥0 → Ω → ℝ)
    (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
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
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω ≤ s}))
    (κ Λ : ℝ) (hκ : 0 < κ) (hl : 0 ≤ l)
    (hdrop : ∀ᵐ ω ∂S.P, ω ∈ A → ρ ω < T → J (ρ ω) ω - J (σ ω) ω -
      ∫ r in Icc (σ ω : ℝ) (ρ ω), g r.toNNReal ω ≤ -κ + Λ * ((ρ ω : ℝ) - σ ω)) :
    S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) A ≤
      S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)))
        (A ∩ {ω | ρ ω = T}) +
      ENNReal.ofReal (Real.exp (-(l * κ / 2))) *
        S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2))) A +
      ENNReal.ofReal (2 * Λ / κ) * ∫⁻ ω in A, ((ρ ω : ℝ≥0∞) - σ ω)
        ∂(S.P.withDensity (fun ω => ENNReal.ofReal (Real.exp
          (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)))) := by sorry
end DynPrincipalAgent.HJB
