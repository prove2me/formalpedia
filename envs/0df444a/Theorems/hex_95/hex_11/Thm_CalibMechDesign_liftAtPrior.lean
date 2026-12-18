-- Prove2me | Theorems.hex_95.hex_11.Thm_CalibMechDesign_liftAtPrior
-- name    : CalibMechDesign.liftAtPrior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:52:44.089068+00:00
-- url     : https://prove2.me/theorems/95112cb1-4833-5358-8540-7a5584ff9eaf
-- title:
--   Lifting a one-state implementation to an unrevealed prior
-- statement:
--   Let $q$ be a fixed prior and give the one-state agent expected utility $\bar u(a,t)=\sum_\omega q(\omega)u(a,t,\omega)$. If a one-state dynamic mechanism implements $v(a,t)$, a dynamic mechanism under prior $q$ implements
--   $$\vartheta(a,t,\omega)=q(\omega)v(a,t).$$
--
--   The continuation mechanism can be used after disclosure of any fixed posterior.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Steps 1 and 3, pp. 56–60, equation (C.39).

import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Filter Topology

theorem CalibMechDesign.liftAtPrior {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → ℝ)
    (h : ∃ φ : DynMech Unit Θ A, DynImplements (Measure.dirac ()) f (fun a t _ => payoffAt u p a t)
      a0 φ (fun a t _ => v a t)) :
    ∃ ψ : DynMech Ω Θ A, DynImplements (priorMeasure p) f u a0 ψ (fun a t ω => p ω * v a t) := by sorry
