-- Prove2me | Theorems.hex_c6.hex_7e.Thm_DynPrincipalAgent_HJB_remark_3_5_optional
-- name    : DynPrincipalAgent.HJB.remark_3_5_optional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:02:51.052917+00:00
-- url     : https://prove2.me/theorems/c67e8a59-3fd7-559b-894b-3328746d9813
-- title:
--   Remark 3.5 at optional times: random version of Lemma 3.4
-- statement:
--   This is Remark 3.5, the random version of Lemma 3.4, for an optional time $\tau$. Let Assumption 2.2 hold, $t<T$, and $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with $J$ a continuous version of $\int Z\,dB$ and continuation value $\mathcal X=\mathcal X^{\theta;t,x,\eta,Z}$. Let $\delta\ge0$, $D\in\mathbb R$, and let $\tau\ge t$ be an $\mathbb F^t$-optional time ($\{\tau<s\}\in\mathcal F^t_s$ for all $s$) with $\tau\le T-\delta$ and
--   $$
--   \overline L^\theta_\tau-D\le\mathcal X_\tau\le\overline L^\theta_\tau\qquad\text{almost surely.}
--   $$
--   Then there is a version $\xi$ of $\mathcal X_\tau$ ($\xi=\mathcal X_\tau$ a.s.) with the following property. For every $n\ge1$ with $D\le n\delta$, the concatenation
--   $$
--   (\eta,Z)\,\mathbf 1_{[t,\tau]}+\big(\eta^{\theta;\tau,\xi},0\big)\,\mathbf 1_{(\tau,T]}
--   $$
--   belongs to $\mathcal A^\theta_{t,x}$. Here $\eta^{\theta;\tau,\xi}$ is the contract (3.6) with parameter $n$ started at $(\tau,\xi)$, and $J_{\tau\wedge((s\vee t)\wedge T)}-J_t$ is a continuous version of the new stochastic integral.
--
--   In the paper Remark 3.5 is applied at quitting times $\tau\le\tau^{\theta;t,\eta}\wedge T_\delta$, for instance in (4.13) and (4.15). In the formal setting with a non-completed filtration these are optional times, so this version is the one that applies.
--
--   **Formalization Note.** The switch is at $\{s\le\tau\}$ rather than $[t,\tau)$, and the payment is set to $C_0$ beyond $T$. Neither change affects any quantity on $[t,T]$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 3.5 (p. 14), Lemma 4.7 (4.13) and proof of Proposition 4.2 (i) (4.15), pp. 21; quitting times (3.9).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem remark_3_5_optional {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    {δ D : ℝ} (hδ : 0 ≤ δ) (hτδ : ∀ ω, (τ ω : ℝ) + δ ≤ M.T)
    (hX : ∀ᵐ ω ∂S.P, M.Lbar θ (τ ω) - D ≤ M.fwd θ t x η Z J (τ ω) ω ∧
      M.fwd θ t x η Z J (τ ω) ω ≤ M.Lbar θ (τ ω)) :
    ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω) ∧
      ∀ n : ℕ, 0 < n → D ≤ n * δ →
        ∃ J', M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then η s ω else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
          ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by sorry
end DynPrincipalAgent.HJB
