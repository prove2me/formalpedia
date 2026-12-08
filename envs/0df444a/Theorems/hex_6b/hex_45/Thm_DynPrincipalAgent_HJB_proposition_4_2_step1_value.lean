-- Prove2me | Theorems.hex_6b.hex_45.Thm_DynPrincipalAgent_HJB_proposition_4_2_step1_value
-- name    : DynPrincipalAgent.HJB.proposition_4_2_step1_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:12:46.42948+00:00
-- url     : https://prove2.me/theorems/6b453167-3b46-5fcd-9ed3-afb7494c67e9
-- title:
--   Prop 4.2 (ii) Step 1: value of the concatenated contract
-- statement:
--   Let $0\le t\le t_1\le T$, $x\in\mathbb R$, and let $g$ be the value of a new hire. Let $\eta^0$ be a deterministic, measurable payment on $[t,t_1)$ with $-K_0\le\eta^0\le C_0$, such that $r\mapsto f(\theta;r,\eta^0_r)$ is integrable on $[t,t_1]$ and the deterministic utility stays strictly above the lower barrier:
--   $$
--   \underline L^\theta_s< x-\int_t^s f(\theta;r,\eta^0_r)\,dr,\qquad s\in[t,t_1).
--   $$
--   Put $x_1=x-\int_t^{t_1}f(\theta;r,\eta^0_r)\,dr$. If $v=J(\theta;t_1,x_1,\eta,Z)$ is the principal's value
--   $$
--   \mathbb E^{\theta,Z}\Big[\int_{t_1}^{\tau}\big[I^h(\theta;s,Z_s)-\eta_s\big]ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big]
--   $$
--   of some $(\eta,Z)\in\mathcal A^\theta_{t_1,x_1}$, then
--   $$
--   v-\int_t^{t_1}\eta^0_r\,dr
--   $$
--   is the principal's value $J(\theta;t,x,\eta^\delta,Z^\delta)$ of the concatenated contract $(\eta^\delta,Z^\delta)=(\eta^0,0)\mathbf 1_{[t,t_1)}+(\eta,Z)\mathbf 1_{[t_1,T]}\in\mathcal A^\theta_{t,x}$. That is,
--   $$
--   J(\theta;t_1,x_1,\eta,Z)-J(\theta;t,x,\eta^\delta,Z^\delta)=\int_t^{t_1}\eta^0_r\,dr .
--   $$
--
--   This is the identity in Step 1 of the proof of Proposition 4.2 (ii) (p. 23). There $t=0$, $t_1=\delta$, and $\eta^0$ is the contract (4.19), so $x_1=x_\delta$; since $\eta^0\le C_0$, it gives $u_1(\theta;\delta,x_\delta)-u_1(\theta;0,x)\le C_0\delta$. The identity holds for every new-hire value $g$, in particular $g=\bar u_0$ (giving $J_1$ and $u_1$) and $g=\bar u_{n-1}$ (giving $u_n$ of (5.1)).
--
--   **Formalization Note.** The set of values is `Model.valSetWith g θ t x`, recording genuine expectations under $\mathbb P^{\theta,Z}$ of (2.16). Assumption 2.2 (`A22`) is used for $I^h(\theta;s,0)=0$ and $H(\theta;s,0)=0$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4, proof of Proposition 4.2 (ii), Step 1, p. 23 (J1(θ; δ, xδ, η, Z) − J1(θ; 0, x, ηδ, Zδ) = ∫_0^δ η0_s ds ≤ C0 δ).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_step1_value {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t t₁ : ℝ≥0} (htt₁ : t ≤ t₁)
    (ht₁T : t₁ ≤ M.T) (g : ℝ → ℝ) (x : ℝ) (η₀ : ℝ≥0 → ℝ) (hη₀m : Measurable η₀)
    (hη₀b : ∃ K₀ : ℝ, ∀ r : ℝ≥0, t ≤ r → r < t₁ → -K₀ ≤ η₀ r ∧ η₀ r ≤ M.C₀)
    (h₀ : IntegrableOn (fun r : ℝ => M.f θ r (η₀ r.toNNReal)) (Icc (t : ℝ) t₁))
    (hpath : ∀ s : ℝ≥0, t ≤ s → s < t₁ →
      M.Lund θ s < x - ∫ r in Icc (t : ℝ) s, M.f θ r (η₀ r.toNNReal))
    {v : ℝ}
    (hv : v ∈ M.valSetWith S g θ t₁ (x - ∫ r in Icc (t : ℝ) t₁, M.f θ r (η₀ r.toNNReal))) :
    v - ∫ r in Icc (t : ℝ) t₁, η₀ r.toNNReal ∈ M.valSetWith S g θ t x := by sorry
end DynPrincipalAgent.HJB
