-- Prove2me | Theorems.hex_7d.hex_22.Thm_CalibMechDesign_truthfulPayoffBound
-- name    : CalibMechDesign.truthfulPayoffBound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:53:54.516009+00:00
-- url     : https://prove2.me/theorems/7d228920-c503-55ef-9653-e93efc49690d
-- title:
--   A supporting payoff bound for truthful dynamic occupation
-- statement:
--   Take a full-participation direct dynamic mechanism, under which truth is optimal and the occupation converges to $v$ under prior $p$. For every linear objective $L$ on pairs of state priors and joint allocation-type-state masses, there is a posterior $q$ and a rule $r$ which is ex ante IR and lacks profitable undetectable deviations at $q$, such that
--   $$L(p,v)\le L\big(q,(q(\omega)f(t)r(a\mid t))_{a,t,\omega}\big).$$
--
--   This is the supporting-hyperplane consequence of the terminal-posterior occupation argument for necessity. It compares the dynamic outcome against one feasible belief-rule pair for the given objective.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, equations (C.27)–(C.38), pp. 50–55. Scalar linear-functional version of the conditional occupation bound.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign Filter Topology

theorem CalibMechDesign.truthfulPayoffBound {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) (φ : DynMech Ω Θ A)
    (hφ : φ.IsMarkov) (hpart : IsFullParticipation a0 φ)
    (hbr : IsBestResponse (priorMeasure p) f a0 u φ truthful)
    (hv : ∀ a t ω, Tendsto (fun T => occupation (priorMeasure p) f a0 φ truthful T a t ω) atTop (𝓝 (v a t ω)))
    (L : StrongDual ℝ ((Ω → ℝ) × (A → Θ → Ω → ℝ))) :
    ∃ (μ : Belief Ω) (r : Θ → Belief A),
      LacksPUD f (payoffAt u μ.val) (fun t => (r t).val) ∧
      ExAnteIR f (payoffAt u μ.val) a0 (fun t => (r t).val) ∧
      L (p,v) ≤ L (μ.val,fun a t ω => μ.val ω * f t * (r t).val a) := by sorry
