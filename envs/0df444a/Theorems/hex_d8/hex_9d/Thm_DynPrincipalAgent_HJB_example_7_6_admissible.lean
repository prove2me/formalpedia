-- Prove2me | Theorems.hex_d8.hex_9d.Thm_DynPrincipalAgent_HJB_example_7_6_admissible
-- name    : DynPrincipalAgent.HJB.example_7_6_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:54:15.633968+00:00
-- url     : https://prove2.me/theorems/d89d9e50-ffb9-54d6-a372-c0ebb0a21193
-- title:
--   Example 7.6: $(\eta,0)\in\mathcal A^{\theta_0}_{0,x_0}$ with $\tau^{\theta_0;0,x_0,\eta,0}=\frac12$
-- statement:
--   Consider the model of Example 7.6: horizon $T=1$, types $\theta_0,\theta_1>0$, $f(\theta;t,\eta)=-e^{-\eta}$, $h(\theta;t,\alpha)=\frac{\alpha^2}{2\theta}$, $c^\theta\equiv e^{-C_0}$, $c^P\equiv0$, $x_0=-2e^{-C_0}$, and the reservations $R^{\theta_0},R^{\theta_1}$ of the example. Let
--   $$\eta_t=C_0\,\mathbf 1_{[0,\frac12)}(t)+\big(C_0-\ln3\big)\,\mathbf 1_{[\frac12,1]}(t).$$
--   Then, on any probability space carrying a Brownian motion, the deterministic contract $(\eta,0)$ is admissible for the agent $\theta_0$ at $(0,x_0)$:
--   $$(\eta,0)\in\mathcal A^{\theta_0}_{0,x_0}.$$
--   Moreover, the agent's quitting time is
--   $$\tau^{\theta_0;0,x_0,\eta,0}=\tfrac12 .$$
--
--   This is the first claim in the proof of Example 7.6. The forward process $X_s=x_0+\int_0^se^{-\eta_r}dr$ stays strictly above the lower barrier $\underline L^{\theta_0}=R^{\theta_0}-e^{-C_0}$ on $[0,\frac12)$. It touches the barrier at $s=\frac12$, and it ends at $X_1=0$. So the principal can induce the first agent to quit at time $\frac12$, and then hire the cheaper agent $\theta_1$.
--
--   **Formalization Note** The type space is `Bool` (`false` $=\theta_0$). The constants $\Lambda_0$, $\Lambda_1$ and the modulus $\rho$ are arbitrary, since they do not enter the admissibility conditions. The stochastic integral $J=\int Z\,dB$ of $Z=0$ is the zero process. `hitTime` is the first time in $[0,T]$ at which $X-\underline L^{\theta_0}\le0$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Example 7.6, proof, p. 37 ("Then one can easily see that (η, 0) ∈ A^{θ0}_{0,x0} with τ^{θ0;0,x0,η,0} = 1/2"); admissibility (2.15), p. 11; quitting time (3.9), p. 13.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem example_7_6_admissible (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (hC : 0 < C₀) (n : ℝ) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 }
    let η : ℝ≥0 → Ω → ℝ := fun s _ => if (s : ℝ) < 1 / 2 then C₀ else C₀ - log 3
    M.InAWith S false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) ∧
      ∀ ω, M.hitTime false 0 x0 η (fun _ _ => 0) (fun _ _ => 0) ω = (1 / 2 : ℝ≥0) := by sorry
end DynPrincipalAgent.HJB
