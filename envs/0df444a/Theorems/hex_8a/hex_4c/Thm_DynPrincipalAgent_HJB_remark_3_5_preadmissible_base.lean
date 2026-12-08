-- Prove2me | Theorems.hex_8a.hex_4c.Thm_DynPrincipalAgent_HJB_remark_3_5_preadmissible_base
-- name    : DynPrincipalAgent.HJB.remark_3_5_preadmissible_base
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:17:03.592987+00:00
-- url     : https://prove2.me/theorems/8a4c9255-03d7-5c77-a8b7-51e69ac61697
-- title:
--   Remark 3.5 with a pre-admissible base contract
-- statement:
--   Assume Assumption 2.2 and let $t<T$. Let $(\eta,Z)$ be a *pre-admissible* contract on $[t,T]$: $\eta\in\mathcal A^P_t$, $Z\in\mathcal A^A_t$, $J$ is a continuous version of $\int Z\,dB$ in $\mathbb F^t$, and almost surely the drift $r\mapsto f(\theta;r,\eta_r)+H(\theta;r,Z_r)$ is integrable on $[t,T]$. The terminal condition $\mathcal X_T=0$ is **not** assumed. Let $\mathcal X=\mathcal X^{\theta;t,x,\eta,Z}$ be the forward process (2.14).
--
--   Let $\tau\in[t,T]$ be an $\mathbb F^t$-optional time, so $\{\tau<s\}\in\mathcal F^t_s$ for all $s$. Let $\xi$ be a random variable such that $s\mapsto\mathbf 1_{\{\tau<s\}}\xi$ is progressively measurable, and let $n\ge1$. Suppose that, almost surely,
--   $$
--   \xi=\mathcal X_\tau,\qquad \xi\le\overline L^\theta_\tau,\qquad \tau+\frac{\overline L^\theta_\tau-\xi}{n}\le T .
--   $$
--   Then the concatenated contract
--   $$
--   (\tilde\eta,\tilde Z)=(\eta,Z)\mathbf 1_{[t,\tau]}+\big(\eta^{\theta;\tau,\xi,n},0\big)\mathbf 1_{(\tau,T]}
--   $$
--   belongs to $\mathcal A^\theta_{t,x}$, where $\eta^{\theta;\tau,\xi,n}$ is the deterministic contract (3.6) of Lemma 3.4 started at $(\tau,\xi)$. Moreover its Itô integral is $J'_s=J_{\tau\wedge((s\vee t)\wedge T)}-J_t$ for all $s$, almost surely.
--
--   This is the random version of Lemma 3.4 in Remark 3.5, in the generality used in Lemma 4.7. There the base contract $(C_0,1)$ is not admissible by itself; only the contract (3.6) after $\tau$ makes the terminal condition hold.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 3.5 (p. 14) and Lemma 3.4 / (3.6); used in Lemma 4.7, (4.13).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem remark_3_5_preadmissible_base {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.IsAP S t η ∧ M.IsAA S t Z ∧ M.IsStochInt S t Z J ∧
      ∀ᵐ ω ∂S.P, IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) M.T)) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) {ξ : Ω → ℝ}
    (hξ : ∀ i, StronglyMeasurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
      (fun q : Iic i × Ω => if τ q.2 < (q.1 : ℝ≥0) then ξ q.2 else 0))
    (n : ℕ) (hn : 0 < n)
    (hε : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω) ∧
      (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T) :
    ∃ J', M.InAWith S θ t x
        (fun s ω => if s ≤ τ ω then η s ω else
          if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by sorry
end DynPrincipalAgent.HJB
