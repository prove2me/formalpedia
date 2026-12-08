-- Prove2me | Theorems.hex_d4.hex_1b.Thm_DynPrincipalAgent_HJB_proposition_4_2_step1_path
-- name    : DynPrincipalAgent.HJB.proposition_4_2_step1_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:10:10.048471+00:00
-- url     : https://prove2.me/theorems/d41b603a-657c-5067-8e51-334c9bace9cf
-- title:
--   Proposition 4.2 (ii), Step 1: a deterministic contract keeping $\underline L^\theta<X\le\overline L^\theta$ on $[t_0,t_0+\delta]$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$. Let $0\le t_0$, $\delta\ge0$ with $t_0+\delta\le T$, and $\underline L^\theta_{t_0}<x\le\overline L^\theta_{t_0}$. Let $\kappa\ge\max(\Lambda_1,\Lambda_0)$. Then there is $\bar t\in[t_0,t_0+\delta]$ with the following property. Define the deterministic payment
--   $$
--   \eta^0_r=I^f(\theta;r,-\kappa)\,\mathbf 1_{[t_0,\bar t]}(r)+C_0\,\mathbf 1_{(\bar t,t_0+\delta]}(r),
--   $$
--   and the continuation utility of the contract $(\eta^0,0)$,
--   $$
--   X_s=x-\int_{t_0}^s f(\theta;r,\eta^0_r)\,dr .
--   $$
--   Then:
--
--   1. $C_0-\Lambda_0\kappa\le\eta^0_r\le C_0$ for $r\in[t_0,t_0+\delta]$;
--   2. $\underline L^\theta_s<X_s\le\overline L^\theta_s$ for all $s\in[t_0,t_0+\delta]$;
--   3. $0\le X_{t_0+\delta}-x\le(\kappa+\Lambda_0)\,\delta$.
--
--   Here $\bar t$ is the first time $x+\kappa(s-t_0)$ reaches $\overline L^\theta_s$, capped at $t_0+\delta$. This is Step 1 of the proof of Proposition 4.2 (ii), with $t_0=0$, $t$ replaced by $\bar t$, and $x_\delta=X_{\delta}$. The contract first pushes the utility up at rate $\kappa$, faster than the lower barrier can move. Once the utility reaches the upper barrier, the payment $C_0$ keeps it there. Concatenating $(\eta^0,0)$ with an arbitrary contract started at $(\delta,x_\delta)$ yields $u_1(\theta;\delta,x_\delta)-u_1(\theta;0,x)\le C_0\delta$.
--
--   **Formalization Note** The paper uses the rate $\Lambda_1$ and needs $I^f(\theta;\cdot,-\Lambda_1)$ to exist, which requires $-\Lambda_1\le f(\theta;\cdot,C_0)$. The rate is therefore taken as any $\kappa\ge\max(\Lambda_1,\Lambda_0)$, which is possible since $\underline L^\theta$ is also $\kappa$-Lipschitz.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (ii), Step 1, p. 23: "t := inf{s ≥ 0 : x + Λ1 s = L̄θ_s} ∧ δ; η0_s := If(θ; s, −Λ1)1_{[0,t]}(s) + C0 1_{(t,δ]}(s); xδ := X^{θ;0,x,η0,0}_δ. Then it is clear that Lθ_s < X^{θ;0,x,η0,0}_s ≤ L̄θ_s, s ∈ [0, δ]; |xδ − x| ≤ Cδ."

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem proposition_4_2_step1_path {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {t0 δ κ x : ℝ} (ht0 : 0 ≤ t0) (hδ : 0 ≤ δ)
    (htδ : t0 + δ ≤ M.T) (hκ1 : M.Λ₁ ≤ κ) (hκ0 : M.Λ₀ ≤ κ)
    (hx1 : M.Lund θ t0 < x) (hx2 : x ≤ M.Lbar θ t0) :
    ∃ tb ∈ Icc t0 (t0 + δ),
      (∀ r ∈ Icc t0 (t0 + δ), M.C₀ - M.Λ₀ * κ ≤ (if r ≤ tb then M.If θ r (-κ) else M.C₀) ∧ (if r ≤ tb then M.If θ r (-κ) else M.C₀) ≤ M.C₀) ∧
      (∀ s ∈ Icc t0 (t0 + δ),
        M.Lund θ s < x - ∫ r in t0..s, M.f θ r ((if r ≤ tb then M.If θ r (-κ) else M.C₀)) ∧
        x - ∫ r in t0..s, M.f θ r ((if r ≤ tb then M.If θ r (-κ) else M.C₀)) ≤ M.Lbar θ s) ∧
      0 ≤ (x - ∫ r in t0..(t0 + δ), M.f θ r ((if r ≤ tb then M.If θ r (-κ) else M.C₀))) - x ∧
      (x - ∫ r in t0..(t0 + δ), M.f θ r ((if r ≤ tb then M.If θ r (-κ) else M.C₀))) - x ≤ (κ + M.Λ₀) * δ := by sorry
end DynPrincipalAgent.HJB
