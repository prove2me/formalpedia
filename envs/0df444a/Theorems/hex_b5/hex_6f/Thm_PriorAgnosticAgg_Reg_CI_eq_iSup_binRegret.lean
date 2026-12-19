-- Prove2me | Theorems.hex_b5.hex_6f.Thm_PriorAgnosticAgg_Reg_CI_eq_iSup_binRegret
-- name    : PriorAgnosticAgg.Reg_CI_eq_iSup_binRegret
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:31:25.574768+00:00
-- url     : https://prove2.me/theorems/b56f6498-36b5-5c5d-893d-265d583957b1
-- title:
--   Lemma 3.3 as an identity: $\mathrm{Reg}_{\Pi^{CI}_\Theta}[f]=\sup$ of the seven-parameter binary-signal regret
-- statement:
--   Lemma 3.3 reduces the conditionally independent problem to binary signals, and the proof of Theorem 3.2 turns it into a seven-variable program. This theorem states the reduction as an exact identity.
--
--   Fix a state space $\Theta=\{\theta_1,\theta_2\}$ with $0\le\theta_1\le\theta_2\le1$, and an aggregation function $f:[0,1]^2\to[0,1]$ that is Borel measurable. Then
--   $$\mathrm{Reg}_{\Pi^{CI}_{\Theta}}[f]\;=\;\sup_{\lambda,u_1,v_1,u_2,v_2\in[0,1]}L\big(f\mid\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2)\big).$$
--   Here the left side is the worst-case regret over all priors and all conditionally independent information structures on $\Theta$, with arbitrary signal spaces. On the right, $L(\cdot)$ is the closed-form regret on the binary-signal structure with prior $\Pr[\theta=\theta_2]=\lambda$ and signal probabilities $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$, $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$.
--
--   The inequality "$\le$" is the content of Lemma 3.3 (the two-point reduction of Eqn. (6)). The inequality "$\ge$" holds because every binary-signal configuration is realized by an information structure. Consequently, upper bounds on the worst-case regret (Theorem 3.2, Propositions 3.5 and 5.3) are equivalent to bounds on the explicit seven-parameter function, and lower bounds on that function are lower bounds on the worst-case regret.
--
--   **Formalization Note** The left side is `Reg f (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂)` in `EReal`, `binRegret` is the closed form, and `IsAggFn f` means $f$ maps $[0,1]^2$ into $[0,1]$.
-- source:
--   arXiv:2604.24517v2, Lemma 3.3 (reduction to binary signals) and Eqn. (6), pp. 10-11; seven-variable program in the proof of Theorem 3.2, pp. 11-12

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem Reg_CI_eq_iSup_binRegret (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (θ₁ θ₂ : ℝ) (hθ : IsStatePair θ₁ θ₂) :
    Reg.{u} f (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂)
      = ⨆ (lam : ℝ) (_ : lam ∈ Set.Icc (0:ℝ) 1) (u₁ : ℝ) (_ : u₁ ∈ Set.Icc (0:ℝ) 1)
          (v₁ : ℝ) (_ : v₁ ∈ Set.Icc (0:ℝ) 1) (u₂ : ℝ) (_ : u₂ ∈ Set.Icc (0:ℝ) 1)
          (v₂ : ℝ) (_ : v₂ ∈ Set.Icc (0:ℝ) 1), ((binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
