-- Prove2me | Theorems.hex_8e.hex_90.Thm_DynPrincipalAgent_HJB_lemma_4_7_tau_delta_admissible
-- name    : DynPrincipalAgent.HJB.lemma_4_7_tau_delta_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:24:07.536024+00:00
-- url     : https://prove2.me/theorems/8e90d90b-8e01-5aa0-bfc3-3508ab35221f
-- title:
--   Lemma 4.7: the stopping time $\tau^\delta$ and admissibility of (4.13), corrected
-- statement:
--   Let Assumptions 2.2 and 3.1 hold. Let $\delta>0$, $t+\delta\le T$, and $\underline L^\theta_t\le x\le\overline L^\theta_t$. Let $\mathcal X_s=\mathcal X^{\theta;t,x,C_0,1}_s$ be the agent's forward value (2.14) under the constant contract $(C_0,1)$, with $\int_t^s1\,dB=B_s-B_t$. Let
--
--   $$
--   \tau^\delta=\inf\big\{s\in[t,T-\delta]:\ \mathcal X_s\le\underline L^\theta_s\ \text{or}\ \mathcal X_s\ge\overline L^\theta_s\big\}\wedge(T-\delta)
--   $$
--
--   be the first time $\mathcal X$ leaves the open corridor between the two barriers (Mathlib's `hittingBtwn` of $\min(\mathcal X-\underline L^\theta,\overline L^\theta-\mathcal X)$ into $(-\infty,0]$). Then there exist an $\mathbb F^t$-optional time $\tau$ and a random variable $\xi$ such that:
--
--   1. $t\le\tau\le T-\delta$ everywhere, and $\tau=\tau^\delta$ almost surely;
--   2. almost surely, $\xi=\mathcal X_\tau$ and $\underline L^\theta_\tau\le\xi\le\overline L^\theta_\tau$;
--   3. there is $N$ such that for every $n\ge N$ the contract
--   $$
--   (\eta,Z)=\mathbf 1_{[t,\tau]}(C_0,1)+\mathbf 1_{(\tau,T]}\big(\eta^{\theta;\tau,\xi,n},0\big)
--   $$
--   belongs to $\mathcal A^\theta_{t,x}$. Here $\eta^{\theta;\tau,\xi,n}$ is the deterministic contract (3.6) of Lemma 3.4 started at $(\tau,\xi)$.
--
--   This is the admissibility statement $(\eta^{\theta;t,x},Z^{\theta;t,x})\in\mathcal A^\theta_{t,x}$ of Lemma 4.7, for the contract (4.13). The stopping time is corrected to stop also at the upper barrier $\overline L^\theta$. Stopping only at $\tau^{\theta;t,x,C_0,1}\wedge T_\delta$, as in (4.13), allows $\mathcal X_{\tau}>\overline L^\theta_\tau$ on $\{\tau=T_\delta\}$, from which no admissible continuation exists (see (2.18)). The paper's hypothesis $\underline L^\theta_t<x\le\underline L^\theta_t+\delta$ implies the hypothesis $\underline L^\theta_t\le x\le\overline L^\theta_t$ used here for small $\delta$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (p. 21), (4.13) (tau^delta = tau^{theta;t,x,C0,1} wedge T_delta, corrected to also stop at the upper barrier); Remark 3.5; Lemma 3.4, (3.6); (2.18).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_tau_delta_admissible {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t δ : ℝ≥0} (hδ : 0 < δ)
    (htδ : t + δ ≤ M.T) {x : ℝ} (hx1 : M.Lund θ t ≤ x) (hx2 : x ≤ M.Lbar θ t) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) ∧
      (∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T - δ) ∧
      (τ =ᵐ[S.P] hittingBtwn (fun s ω => min
          (M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω - M.Lund θ s)
          (M.Lbar θ s - M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω))
          (Iic 0) t (M.T - δ)) ∧
      ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P,
          ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω ∧
          M.Lund θ (τ ω) ≤ ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω)) ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          M.InA S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) := by sorry
end DynPrincipalAgent.HJB
