-- Prove2me | Theorems.hex_d4.hex_f2.Thm_DynPrincipalAgent_HJB_prop_2_8_extension
-- name    : DynPrincipalAgent.HJB.prop_2_8_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:27:44.959853+00:00
-- url     : https://prove2.me/theorems/d4f23817-1fa3-5257-8905-80406b4e017f
-- title:
--   Prop. 2.8, Case 2: the extended contract satisfies $Y^\delta_s\ge R^\theta_s$ on $[0,\delta]$
-- statement:
--   Let Assumptions 2.2 and 2.7 hold, let $\theta$ be a type, and let $0\le a\le a+\delta\le T$. Put $\delta':=\rho(\delta)+\Lambda_0\delta$, where $\rho$ is the modulus of continuity of Assumption 2.2 (iii). If $y\ge R^\theta_{a+\delta}$, then
--   $$R^\theta_s\le y+\delta'+\int_s^{a+\delta}f(\theta;r,C_0)\,dr\qquad\text{for all }s\in[a,a+\delta].$$
--
--   This is the deterministic step in Case 2 of the proof of Proposition 2.8 (with $a=0$ and $y=Y_\delta$). The right side is the agent's continuation utility $Y^\delta_s$ under the extended contract, which pays $\eta=C_0$ with $Z=0$ on $[0,\delta]$ and starts the continuation from $Y_\delta+\delta'$. The inequality shows that this contract meets the individual reservation constraint $Y^\delta_s\ge R^\theta_s$ on the initial period. The proof uses $f(\theta;r,C_0)\ge-\Lambda_0$ and the uniform continuity of $R^\theta$ with modulus $\rho$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, proof of Proposition 2.8, Step 2, p. 40 (Case 2: "Y^δ_s = Y^δ_δ + ∫_s^δ f(θ; r, C0)dr ≥ Y^δ_δ − Λ0δ = Yδ + ρ(δ) ≥ R^θ_δ + ρ(δ) ≥ R^θ_s, s ∈ [0, δ]").

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem prop_2_8_extension {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (h27 : M.A27) (θ : Θ)
    {a δ y : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (haT : a + δ ≤ M.T) (hy : M.R θ (a + δ) ≤ y) :
    ∀ s ∈ Icc a (a + δ),
      M.R θ s ≤ y + (M.ρ δ + M.Λ₀ * δ) + ∫ r in s..(a + δ), M.f θ r M.C₀ := by sorry
end DynPrincipalAgent.HJB
