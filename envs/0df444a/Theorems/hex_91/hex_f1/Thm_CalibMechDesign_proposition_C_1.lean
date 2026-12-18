-- Prove2me | Theorems.hex_91.hex_f1.Thm_CalibMechDesign_proposition_C_1
-- name    : CalibMechDesign.proposition_C_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:55:10.651517+00:00
-- url     : https://prove2.me/theorems/91f1752e-132d-507d-bbab-95b472aa5e05
-- title:
--   Proposition C.1 — no profitable undetectable deviations and ex ante IR suffice without state uncertainty
-- statement:
--   Without state uncertainty (agent payoff $u':A\times\Theta\to\mathbb R$, types i.i.d. $f$, limit-of-means preferences), let $\vartheta'(a,\theta)=f(\theta)\alpha'(a\mid\theta)\in\Delta(A\times\Theta)$ be such that $\alpha'$ lacks profitable undetectable deviations (Definition 7) and is ex ante individually rational (Definition 8). Then a dynamic mechanism exists that implements $\vartheta'$: the agent has a best response under which the occupation measure on $A\times\Theta$ converges to $\vartheta'$.
--
--   Differences from the source:
--   - encoding: a setting without state uncertainty → the dynamic-mechanism framework with a one-point state space (Unit); reason: same game
--   - reading: a dynamic mechanism implements ϑ' → a best response (p,σ) exists and the occupation measure on A × Θ converges to ϑ' (Section 5.2's notion, no truthtelling built in); reason: implementation as defined in Section 5.2 and Appendix C.2 (PDF 31, 50)
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Proposition C.1, p. 56 (PDF 57)

import Mathlib
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

namespace CalibMechDesign

/-- **Proposition C.1** (Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2,
Proposition C.1, p. 56 (PDF 57)). Let `ϑ'(a,θ) = f(θ) α'(a|θ) ∈ Δ(A × Θ)` be such that `α'` lacks
profitable undetectable deviations and is ex ante individually rational. Then a dynamic mechanism
exists that implements `ϑ'`.

**Formalization Note.** The fictitious setting without state uncertainty (PDF 56): agent payoff
`u' : A × Θ → ℝ`, `θ ~ f` i.i.d.; Definitions 7 and 8 are taken for `u'`. The state space is a
single point (`Unit`). Implementation is that of Section 5.2: the agent has a best response
`(p,σ)` (D.8) and the occupation measure on `A × Θ` converges to `ϑ'`. -/
theorem proposition_C_1 {Θ A : Type*} [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (v : A → Θ → ℝ) (a0 : A) (α' : Θ → A → ℝ)
    (hα : ∀ θ, α' θ ∈ stdSimplex ℝ A) (hlud : LacksPUD f v α') (hir : ExAnteIR f v a0 α') :
    ∃ ϕ : DynMech Unit Θ A, DynImplements (MeasureTheory.Measure.dirac ()) f (fun a θ _ => v a θ)
      a0 ϕ (fun a θ _ => f θ * α' θ a) := by sorry

end CalibMechDesign
