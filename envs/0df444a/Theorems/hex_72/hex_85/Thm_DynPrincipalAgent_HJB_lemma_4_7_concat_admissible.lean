-- Prove2me | Theorems.hex_72.hex_85.Thm_DynPrincipalAgent_HJB_lemma_4_7_concat_admissible
-- name    : DynPrincipalAgent.HJB.lemma_4_7_concat_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:17:06.455518+00:00
-- url     : https://prove2.me/theorems/72854563-6a3c-5664-a2dc-9a5dcbeb5adf
-- title:
--   Lemma 4.7: the concatenated contract (4.13) is admissible
-- statement:
--   Assume Assumption 2.2. Let $t<T$, $x\in\mathbb R$, and let $\tau\in[t,T]$ be an $\mathbb F^t$-optional time. Let $\mathcal X_s=\mathcal X^{\theta;t,x,C_0,1}_s$ be the forward process (2.14) of the constant contract $(C_0,1)$, with Itô integral $\int_t^s1\,dB=B^t_s$.
--
--   Then there is a random variable $\xi$ with $\xi=\mathcal X_\tau$ almost surely and the following property. For every $n\ge1$ such that, almost surely,
--   $$
--   \xi\le\overline L^\theta_\tau\qquad\text{and}\qquad \tau+\frac{\overline L^\theta_\tau-\xi}{n}\le T,
--   $$
--   the contract
--   $$
--   (\eta,Z)=\mathbf 1_{[t,\tau]}(C_0,1)+\mathbf 1_{(\tau,T]}\big(\eta^{\theta;\tau,\xi,n},0\big)
--   $$
--   belongs to $\mathcal A^\theta_{t,x}$. Here $\eta^{\theta;\tau,\xi,n}$ is the deterministic contract (3.6) of Lemma 3.4 started at $(\tau,\xi)$.
--
--   This is the admissibility claim $(\eta^{\theta;t,x},Z^{\theta;t,x})\in\mathcal A^\theta_{t,x}$ of Lemma 4.7 for the contract (4.13). Take $\tau$ to be (an optional version of) the stopping time $\tau^\delta$. The fitting condition then holds once $n\delta\ge\sup(\overline L^\theta-\underline L^\theta)$, provided $\tau\le T-\delta$ and $\underline L^\theta_\tau\le\xi\le\overline L^\theta_\tau$. That requires stopping also when $\mathcal X$ reaches the upper barrier $\overline L^\theta$.
--
--   **Formalization Note.** The switch is placed at $\{s\le\tau\}$ rather than $[t,\tau)$; the two contracts differ only at the single time $s=\tau$, which affects no integral.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (p. 21), (4.13); Remark 3.5 (p. 14); Lemma 3.4, (3.6).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_concat_admissible {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) (x : ℝ)
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T) :
    ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P,
        ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω) ∧
      ∀ n : ℕ, 0 < n → (∀ᵐ ω ∂S.P, ξ ω ≤ M.Lbar θ (τ ω) ∧
          (τ ω : ℝ) + (M.Lbar θ (τ ω) - ξ ω) / n ≤ M.T) →
        M.InA S θ t x
          (fun s ω => if s ≤ τ ω then M.C₀ else
            if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
          (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) := by sorry
end DynPrincipalAgent.HJB
