-- Prove2me | Theorems.hex_58.hex_ff.Thm_DynPrincipalAgent_HJB_example_7_6_standing
-- name    : DynPrincipalAgent.HJB.example_7_6_standing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:46:21.702699+00:00
-- url     : https://prove2.me/theorems/58ff1d39-c832-5b0e-8c1e-3af920f63692
-- title:
--   Example 7.6 satisfies Assumptions 2.2 and 3.1
-- statement:
--   Consider the model of Example 7.6: horizon $T=1$, two agent types $\Theta=\{\theta_0,\theta_1\}$ with $\theta_0,\theta_1>0$, a payment bound $C_0>0$, and a constant $n\ge1$. The data are
--   $$f(\theta;t,\eta)=-e^{-\eta},\qquad h(\theta;t,\alpha)=\frac{\alpha^2}{2\theta},\qquad c^\theta\equiv e^{-C_0},\qquad c^P\equiv0 .$$
--   With $x_0=-2e^{-C_0}$, the individual reservations are
--   $$R^{\theta_0}_t=\big[x_0+3e^{-C_0}t\big]\mathbf 1_{[0,\frac12)}(t)-e^{-C_0}(1-t)\,\mathbf 1_{[\frac12,1]}(t),\qquad R^{\theta_1}_t=\big[x_0-nt\big]\mathbf 1_{[0,\frac12)}(t)+2\big[x_0-\tfrac n2\big](1-t)\,\mathbf 1_{[\frac12,1]}(t).$$
--   Then there exist constants $\Lambda_0,\Lambda_1$ and a linear modulus of continuity $\rho(\delta)=K\delta$ for which this model satisfies Assumption 2.2 and Assumption 3.1 (hence also Assumption 2.7).
--
--   This verifies that Example 7.6, where the principal prefers to induce the first agent to quit, lies within the framework of the paper. In particular, all results proved under the standing assumptions apply to it. The agent's optimal effort is $I^h(\theta;t,z)=\theta z$.
--
--   **Formalization Note** The type space is `Bool` (`false` $=\theta_0$, `true` $=\theta_1$). The model is written as a `Model` structure; `Model.Standing` bundles `A22` and `A31`. The constants are explicit in the proof: $\Lambda_0=e^{C_0}+\theta_0+\theta_0^{-1}+\theta_1+\theta_1^{-1}+n+2$ and $\Lambda_1=K=2n+4$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Example 7.6, p. 36 (model data), with Assumption 2.2 (p. 8), Assumption 2.7 (p. 11), Assumption 3.1 (p. 12); the agent's effort θZ appears in the proof on p. 37.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem example_7_6_standing (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    ∃ Λ₀ Λ₁ K : ℝ, Model.Standing (Θ := Bool)
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 } := by sorry
end DynPrincipalAgent.HJB
