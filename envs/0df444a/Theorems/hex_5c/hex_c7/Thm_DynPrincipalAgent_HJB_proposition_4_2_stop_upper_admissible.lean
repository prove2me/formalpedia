-- Prove2me | Theorems.hex_5c.hex_c7.Thm_DynPrincipalAgent_HJB_proposition_4_2_stop_upper_admissible
-- name    : DynPrincipalAgent.HJB.proposition_4_2_stop_upper_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:39:18.126436+00:00
-- url     : https://prove2.me/theorems/5cc79c4b-5b9b-5767-a4f4-e5cd5d605dd9
-- title:
--   (4.15): stopping a contract at the upper barrier and paying $(C_0,0)$ keeps it admissible
-- statement:
--   Let Assumption 2.2 hold, let $t<T$, and let $(\eta,Z)\in\mathcal A^\theta_{t,x}$ be an admissible contract, with $J$ a continuous version of $\int Z\,dB$ and agent's continuation value $\mathcal X=\mathcal X^{\theta;t,x,\eta,Z}$ given by (2.14). Let $\tau$ be an $\mathbb F^t$-stopping time with $t\le\tau\le T$ at which the continuation value sits on the upper barrier:
--   $$
--   \mathcal X_\tau=\overline L^\theta_\tau\qquad\text{almost surely.}
--   $$
--   Then the contract that follows $(\eta,Z)$ up to $\tau$ and pays $(C_0,0)$ afterwards,
--   $$
--   (\eta'_s,Z'_s)=(\eta_s,Z_s)\,\mathbf 1_{\{s\le\tau\}}+(C_0,0)\,\mathbf 1_{\{s>\tau\}},
--   $$
--   is again admissible, $(\eta',Z')\in\mathcal A^\theta_{t,x}$. Its stochastic integral has the continuous version
--   $$
--   J'_s=J_{\tau\wedge((s\vee t)\wedge T)}-J_t ,
--   $$
--   which holds almost surely, simultaneously for all $s$.
--
--   This is the branch $\mathbf 1_{\{\tau=\overline\tau\}}(C_0,0)$ of the modified contract (4.15) in the proof of Proposition 4.2 (i). There $\overline\tau$ is the time the shifted value $\mathcal X+\delta$ reaches $\overline L^\theta$; afterwards the constant contract $(C_0,0)$ keeps the agent's value on $\overline L^\theta$ until $T$, since $\overline L^\theta_s=\int_s^T f(\theta;r,C_0)\,dr$.
--
--   **Formalization Note.** The paper switches on $[t,\tau)$ and $[\tau,T)$; here the switch is at $\{s\le\tau\}$ and $\{s>\tau\}$. This changes the contract only at the single time $\tau$, which affects no integral but makes progressive measurability immediate. The stopping-time property is measurability of $\{\tau\le s\}$ in $\mathcal F^t_s$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 21, proof of Proposition 4.2 (i), construction (4.15) (branch on {τ = τ̄}) and the claim (η^δ, Z^δ) ∈ A^θ_{0,x_δ}.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_stop_upper_admissible {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω)
    (hτT : ∀ ω, τ ω ≤ M.T)
    (hhit : ∀ᵐ ω ∂S.P, M.fwd θ t x η Z J (τ ω) ω = M.Lbar θ (τ ω)) :
    ∃ J', M.InAWith S θ t x (fun s ω => if s ≤ τ ω then η s ω else M.C₀)
        (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
      ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by sorry
end DynPrincipalAgent.HJB
