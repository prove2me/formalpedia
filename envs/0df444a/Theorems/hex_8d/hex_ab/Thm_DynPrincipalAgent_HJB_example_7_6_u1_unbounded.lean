-- Prove2me | Theorems.hex_8d.hex_ab.Thm_DynPrincipalAgent_HJB_example_7_6_u1_unbounded
-- name    : DynPrincipalAgent.HJB.example_7_6_u1_unbounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:17:03.015928+00:00
-- url     : https://prove2.me/theorems/8dab2a18-3e34-5e58-bc71-09ff403f878f
-- title:
--   Example 7.6: $u_1(\theta_0;0,x_0)\to\infty$ as $n\to\infty$
-- statement:
--   Consider Example 7.6: $T=1$, two agent types $\Theta=\{\theta_0,\theta_1\}\subset(0,\infty)$, $f(\theta;t,\eta)=-e^{-\eta}$, $h(\theta;t,\alpha)=\frac{\alpha^2}{2\theta}$, $c^\theta\equiv e^{-C_0}$, $c^P\equiv0$, $x_0=-2e^{-C_0}$. The individual reservations are
--   $$
--   R^{\theta_0}_t=\big[x_0+3e^{-C_0}t\big]\mathbf 1_{[0,\frac12)}(t)-e^{-C_0}(1-t)\mathbf 1_{[\frac12,1]}(t),
--   $$
--   $$
--   R^{\theta_1}_t=\big[x_0-nt\big]\mathbf 1_{[0,\frac12)}(t)+2\big[x_0-\tfrac n2\big](1-t)\mathbf 1_{[\frac12,1]}(t),
--   $$
--   for a parameter $n\ge1$. For every bound $B\in\mathbb R$, for all sufficiently large $n$ the model satisfies the standing assumptions (with suitable constants $\Lambda_0,\Lambda_1$ and modulus $\rho(\delta)=K\delta$) and
--   $$
--   u_1(\theta_0;0,x_0)\ \ge\ B .
--   $$
--   In other words, $u_1(\theta_0;0,x_0)\to\infty$ as $n\to\infty$.
--
--   This is the conclusion of the proof of Example 7.6: $u_1(\theta_0;0,x_0)\ge\frac12\ln(n+4e^{-C_0})-\frac12C_0\to\infty$. Allowing the expensive agent $\theta_0$ to quit, so that the principal can hire the increasingly cheap agent $\theta_1$, becomes arbitrarily valuable. This is why committed contracts can be sub-optimal when there are several types of agents.
--
--   **Formalization Note** The model is the `Model Bool` with `false` $=\theta_0$ and `true` $=\theta_1$. "For all sufficiently large $n$" is `∀ᶠ n in atTop`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Example 7.6 and its proof, pp. 36-37: "Therefore, u1(θ0; 0, x0) ≥ 1/2 ln(n + 4e^{−C0}) − 1/2 C0 → ∞, as n → ∞."

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem example_7_6_u1_unbounded (C₀ : ℝ) (hC : 0 < C₀) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (B : ℝ) :
    ∀ᶠ n : ℝ in atTop,
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let Mk : ℝ → ℝ → ℝ → Model Bool := fun Λ₀ Λ₁ K =>
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    ∃ Λ₀ Λ₁ K : ℝ, (Mk Λ₀ Λ₁ K).Standing ∧ B ≤ (Mk Λ₀ Λ₁ K).u1 S false 0 x0 := by sorry
end DynPrincipalAgent.HJB
