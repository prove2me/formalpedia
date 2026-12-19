-- Prove2me | Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two
-- name    : PriorAgnosticAgg.binRegret_le_Reg_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:31:21.740639+00:00
-- url     : https://prove2.me/theorems/af126f91-81bb-5b7d-8ee6-2e52d88988ff
-- title:
--   Realizability: the binary-signal regret is at most $\mathrm{Reg}_{\Pi^{CI}_\Theta}$ over two-signal structures
-- statement:
--   This is the realizability half of Lemma 3.3. Every point of the seven-parameter program used in the proofs of Theorem 3.2 and Propositions 3.5 and 5.3 is attained by a genuine information structure.
--
--   Fix states $0\le\theta_1\le\theta_2\le1$, a prior $\lambda=\Pr[\theta=\theta_2]\in[0,1]$, and signal probabilities $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$, $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$ in $[0,1]$. Let $L(f\mid\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2))$ denote the closed-form regret of an aggregation function $f$ on the corresponding conditionally independent binary-signal structure. Then, for every $f$,
--   $$L(f\mid\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2))\;\le\;\sup_{\pi\in\Pi^{CI}_{\{\theta_1,\theta_2\}},\ |S_1|,|S_2|\le2}L(f\mid\Theta,\pi).$$
--   The supremum ranges over conditionally independent information structures on $\Theta=\{\theta_1,\theta_2\}$ in which each expert has at most two signals.
--
--   Every numerical lower-bound instance stated with the closed-form regret therefore transfers to the worst-case regret over the paper's information classes, without any measurability assumption on $f$.
--
--   **Formalization Note** The closed form is `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂`, and the right side is `Reg f (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂ ∧ I.TwoSignals)` with values in `EReal`. The witness is a finite instance on $\{0,1\}\times\{\mathrm H,\mathrm L\}^2$.
-- source:
--   arXiv:2604.24517v2, Lemma 3.3 (reduction to binary signals), p. 10, and the seven-variable program in the proof of Theorem 3.2, pp. 11-12

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem binRegret_le_Reg_two (f : ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ) (hθ : IsStatePair θ₁ θ₂)
    (lam u₁ v₁ u₂ v₂ : ℝ) (hl : lam ∈ Set.Icc (0:ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    ((binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.θ₁ = θ₁ ∧ I.θ₂ = θ₂ ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
