-- Prove2me | Theorems.hex_c7.hex_c2.Thm_DynPrincipalAgent_HJB_lemma_4_7_value_gap_corrected
-- name    : DynPrincipalAgent.HJB.lemma_4_7_value_gap_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T17:01:00.96821+00:00
-- url     : https://prove2.me/theorems/c7c239be-239d-5334-9b46-5b10462eaa7d
-- title:
--   Lemma 4.7 (corrected contract): $\mathbb E^{\theta,1}[(g(t)-P)^+]\le\rho_0(\delta)+C\sqrt\delta$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, $t\ge0$ and $0<\delta\le1$ with $t+2\delta\le T$ and $(1+\Lambda_1+3\Lambda_0)\delta<1/\Lambda_0$, and set $T_\delta=T-\delta$. Let $x\le\underline L^\theta_t+\delta$.
--
--   Run the contract $(C_0,1)$ from $(t,x)$, with utility
--   $$
--   X_s=x-\int_t^s\big[f(\theta;r,C_0)+H(\theta;r,1)\big]dr+B_s-B_t .
--   $$
--   Let $\tau$ be its quitting time (the first hit of $\underline L^\theta$) and $\bar\tau$ the first hit of the upper barrier $\overline L^\theta$, both capped at $T$. The corrected contract of Lemma 4.7 stops $(C_0,1)$ at $\tau\wedge\bar\tau\wedge T_\delta$, and then:
--
--   1. if the agent quits first ($\tau\le T_\delta$, $\tau\le\bar\tau$), the principal receives $g(\tau)$;
--   2. if $X$ reaches $\overline L^\theta$ first ($\bar\tau<\tau$, $\bar\tau\le T_\delta$), the contract continues with $(C_0,0)$, which keeps $X=\overline L^\theta$ and costs $C_0(T-\bar\tau)$;
--   3. otherwise, after $T_\delta$ it continues with a payment $\bar\eta\le C_0$.
--
--   Write $P$ for the resulting payoff. Let $g$ be bounded by $K$ on $[0,T]$ with nondecreasing modulus $\rho_0$, playing the role of $\underline u_0$. Then
--   $$
--   \mathbb E^{\theta,1}\big[(g(t)-P)^+\big]\le\rho_0(\delta)+(\Lambda_0+C_0)\delta+\big(2K+(\Lambda_0+2C_0)T\big)\Big(C_q\sqrt\delta+\frac{e^{\Lambda_0^2T/2}\sqrt{2\delta}}{1/\Lambda_0-(1+\Lambda_1+3\Lambda_0)\delta}\Big),
--   $$
--   with $C_q=2(1+\Lambda_1+3\Lambda_0)+2e^{2\Lambda_0^2}$. In particular $\underline u_0(t)-J_1\le C\rho_0(\delta)+C\sqrt\delta$, which is (4.14).
--
--   This is the estimate (4.14) of Lemma 4.7 for the contract (4.13), corrected so that it is admissible. As stated in the paper, (4.13) runs $(C_0,1)$ until $\tau\wedge T_\delta$, and $X_{T_\delta}$ may exceed $\overline L^\theta_{T_\delta}$. From such a point no admissible continuation exists by (2.18). Stopping also at $\bar\tau$ removes this defect, and the extra case costs only $O(\sqrt\delta)$ in probability.
--
--   **Formalization Note** The payoff is written pathwise with Lean's `hittingBtwn` for both hitting times. The bound is on the positive part, as a lower integral of `ENNReal.ofReal`. Identifying $\mathbb E^{\theta,1}[P]$ with $J_1$ of the concatenated contract is not part of this statement.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (4.13)-(4.14), p. 21, and its proof pp. 42-43; corrected so that the contract is also stopped at the upper barrier (see (2.18)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_value_gap_corrected {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω]
    (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1)
    (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (x : ℝ) (hx : x ≤ M.Lund θ t + δ)
    (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) (ηb : Ω → ℝ → ℝ)
    (hηb : ∀ ω, ∀ s ∈ Icc ((M.T : ℝ) - δ) M.T, ηb ω s ≤ M.C₀) :
    ∫⁻ ω, ENNReal.ofReal (g t -
        (if (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω : ℝ) ≤ (M.T : ℝ) - δ ∧
            M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω ≤
              hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω then
          g (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω) +
            ∫ r in Icc (t : ℝ) (M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω),
              (M.Ih θ r 1 - M.C₀)
        else if ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ) ≤
              (M.T : ℝ) - δ then
          (∫ r in Icc (t : ℝ) ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ),
              (M.Ih θ r 1 - M.C₀)) -
            M.C₀ * ((M.T : ℝ) - ((hittingBtwn (fun (s : ℝ≥0) ω => M.Lbar θ (s : ℝ) -
                M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B s ω) (Iic 0) t M.T ω : ℝ≥0) : ℝ))
        else (∫ r in Icc (t : ℝ) ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r))
        ∂(M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I)
      ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
          (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
          ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
            Real.sqrt δ +
           Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ))) := by sorry
end DynPrincipalAgent.HJB
