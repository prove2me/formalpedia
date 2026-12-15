-- Prove2me | Theorems.hex_9b.hex_bb.Thm_MayersUSQC_proposition_1
-- name    : MayersUSQC.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:48.434489+00:00
-- url     : https://prove2.me/theorems/9bbb5069-7a52-50c9-b2c1-ecb54dae4c11
-- title:
--   Proposition 1 — calculus of probabilistic implications: transitivity, conjunction, strengthening, conditional form
-- statement:
--   For events $A,B,C$ of a probability space and reals $\gamma,\gamma'$:
--   (1) if $A\Rightarrow_\gamma B$ and $B\Rightarrow_{\gamma'}C$ then $A\Rightarrow_{\gamma+\gamma'}C$;
--   (2) if $A\Rightarrow_\gamma B$ and $A\Rightarrow_{\gamma'}C$ then $A\Rightarrow_{\gamma+\gamma'}(B\wedge C)$;
--   (3) if $A\Rightarrow_\gamma B$ then $A\wedge C\Rightarrow_\gamma B$;
--   (4) for a (measurable) event $C$ with $\Pr(C)>0$: $A\Rightarrow_{\gamma|C}B$ if and only if $A\wedge C\Rightarrow_{\gamma\Pr(C)}B$.
--
--   Differences from the source:
--   - generalization: events of the protocol (subsets of its finite outcome space, Section 2.3) → sets of an arbitrary probability space; the conditioning event C measurable; reason: a finite space with all subsets measurable is a special case
--   - reading: A ⇒_{γ|C} B is equivalent to A ∧ C ⇒_{γ×Pr(C)} B → the equivalence for Pr(C) > 0; reason: Pr(·|C) in Definition 2 is undefined when Pr(C) = 0
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 1, p. 356

import Mathlib
import Definitions.hex_49.hex_d1.Def_MayersUSQC_ProbImp

open MeasureTheory ProbabilityTheory

namespace MayersUSQC

/-- arXiv:quant-ph/9802025 (J. ACM 48(3) text), Proposition 1 (p. 356): for any events `A, B, C`
(1) `A ⇒_γ B` and `B ⇒_γ′ C` imply `A ⇒_{γ+γ′} C`; (2) if `A ⇒_γ B` and `A ⇒_γ′ C`, then
`A ⇒_{γ+γ′} (B ∧ C)`; (3) if `A ⇒_γ B`, then `A ∧ C ⇒_γ B`; and `A ⇒_{γ|C} B` is equivalent to
`A ∧ C ⇒_{γ × Pr(C)} B` (for an event `C` of positive probability, where `Pr(· | C)` is defined).
Events are sets of a probability space; `A ∧ C` is `A ∩ C`. -/
theorem proposition_1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω) (γ γ' : ℝ) :
    (ProbImp μ γ A B → ProbImp μ γ' B C → ProbImp μ (γ + γ') A C) ∧
    (ProbImp μ γ A B → ProbImp μ γ' A C → ProbImp μ (γ + γ') A (B ∩ C)) ∧
    (ProbImp μ γ A B → ProbImp μ γ (A ∩ C) B) ∧
    (MeasurableSet C → 0 < μ.real C →
      (CondProbImp μ γ C A B ↔ ProbImp μ (γ * μ.real C) (A ∩ C) B)) := by sorry

end MayersUSQC
