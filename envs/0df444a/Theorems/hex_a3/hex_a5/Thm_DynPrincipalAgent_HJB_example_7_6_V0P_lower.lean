-- Prove2me | Theorems.hex_a3.hex_a5.Thm_DynPrincipalAgent_HJB_example_7_6_V0P_lower
-- name    : DynPrincipalAgent.HJB.example_7_6_V0P_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:00:02.781693+00:00
-- url     : https://prove2.me/theorems/a3a55684-15e0-5df6-a505-8c4f46f1c66c
-- title:
--   Example 7.6: $V^P_0(\theta_1;\frac12)\ge\frac12\ln(n+4e^{-C_0})$
-- statement:
--   Consider the model of Example 7.6: horizon $T=1$, types $\theta_0,\theta_1>0$, $f(\theta;t,\eta)=-e^{-\eta}$, $h(\theta;t,\alpha)=\frac{\alpha^2}{2\theta}$, $c^\theta\equiv e^{-C_0}$, $c^P\equiv0$, $x_0=-2e^{-C_0}$, $n\ge1$, and the reservations $R^{\theta_0},R^{\theta_1}$ of the example. There are constants $\Lambda_0,\Lambda_1$ and a linear modulus $\rho(\delta)=K\delta$ for which the model satisfies Assumptions 2.2 and 3.1, and, on any probability space carrying a Brownian motion,
--   $$V^P_0\big(\theta_1;\tfrac12\big)\ge\tfrac12\ln\big(n+4e^{-C_0}\big).$$
--   Here $V^P_0$ is the principal's value (2.25) over self-enforcing contracts.
--
--   This is the second step in the proof of Example 7.6:
--   $$u_0\big(\theta_1;\tfrac12,x_0-\tfrac n2\big)\ge J_0\big(\theta_1;\tfrac12,\tilde\eta,0\big)=\tfrac12\ln\big(n+4e^{-C_0}\big),\qquad\tilde\eta\equiv-\ln\big(n+4e^{-C_0}\big).$$
--   The witness is the constant contract $(\tilde\eta,0)$ offered at time $\frac12$ to the agent $\theta_1$, starting from his reservation value $R^{\theta_1}_{1/2}=x_0-\frac n2$. His continuation utility then follows $R^{\theta_1}$ exactly, so he never strictly prefers to quit. The principal's reward grows without bound as $n\to\infty$; this is why, in this market, the principal prefers to induce the first agent to quit.
--
--   **Formalization Note** The type space is `Bool` (`true` $=\theta_1$). The value is `Model.V0P`, the supremum of the recorded values `valSet0`. The lower bound uses that this set is bounded above (`V0P_bound`), which is where the standing assumptions enter.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Example 7.6, proof, p. 37 ("(η̃, 0) ∈ A^{θ1}_{1/2, x0−n/2}" and "u0(θ1; 1/2, x0 − n/2) ≥ J0(θ1; 1/2, η̃, Z̃) = ∫_{1/2}^1 [ln(n + 4e^{−C0})]ds = ½ ln(n + 4e^{−C0})"); V^P_0 from (2.25), p. 11.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem example_7_6_V0P_lower (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let Mk : ℝ → ℝ → ℝ → Model Bool := fun Λ₀ Λ₁ K =>
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    ∃ Λ₀ Λ₁ K : ℝ, (Mk Λ₀ Λ₁ K).Standing ∧
      (1 / 2) * log (n + 4 * exp (-C₀)) ≤ (Mk Λ₀ Λ₁ K).V0P S true (1 / 2) := by sorry
end DynPrincipalAgent.HJB
