-- Prove2me | Theorems.hex_ce.hex_45.Thm_StochOptCoupling_proposition_4
-- name    : StochOptCoupling.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:17.275813+00:00
-- url     : https://prove2.me/theorems/ce45f716-69d6-51ea-abc2-ea34d435cc2a
-- title:
--   Proposition 4 (Constrained vs. KG Signals) (corrected: (Φ(P), P) regular) — constrained optima are not strictly Blackwell-dominated by a unique KG optimum
-- statement:
--   Let $\Omega$ be finite and $X=\Delta(\Omega)$. Let $\mathcal P$ be a regular, composition-closed set of martingale kernels such that $\Phi(\mathcal P)$ admits continuous approximations from below, and let $f$ be bounded upper semicontinuous. Suppose the constrained problem is not value-eliminating. Fix a prior $x$ at which the unconstrained (KG) optimal signal $\nu_{KG}$ is unique; the unconstrained problem uses all martingale kernels. Then every constrained-optimal $\nu^\star$ satisfies two properties. First, $\nu^\star$ is not strictly Blackwell-dominated by $\nu_{KG}$: it is not the case that $\nu^\star\preceq\nu_{KG}$ in the Blackwell order while $\nu_{KG}\not\preceq\nu^\star$. Second, when $|\Omega|=2$, $\nu^\star$ weakly Blackwell-dominates $\nu_{KG}$: $\nu_{KG}\preceq\nu^\star$.
--
--   Differences from the source:
--   - correction: Corollary 5 / Proposition 4 assume only P composition-closed (plus the section's regularity of P), and the proof applies Theorem 3 to the pair (Φ(P), P) → adds the premise that Φ(P) admits continuous approximations from below, i.e. (Φ(P), P) is a regular pair; reason: Theorem 3 needs a regular pair; Lemma 6(c) gives every other regularity property of Φ(P), but not this one, and the session could not show it is automatic; the cases excluded are composition-closed regular P whose Φ(P) is not approximable from below (no example is known)
--   - encoding: X = Δ(Ω) with its Borel σ-algebra → ProbabilityMeasure Ω with Mathlib's σ-algebra and the instance binder [BorelSpace (ProbabilityMeasure Ω)]; reason: Mathlib does not yet record that the evaluation σ-algebra on Δ(Ω) is the Borel σ-algebra of the weak topology; this holds for every Polish Ω, so the binder excludes no case
--   - encoding: equal barycenters (Pettis integral of the identity on Δ(Ω)), martingale kernels → ∫ x(A) µ(dx) = ∫ x(A) ν(dx) for every measurable A ⊆ Ω; ∫ y(A) P(dy|x) = x(A) for every x and A; reason: the Pettis integral of the identity is the measure A ↦ ∫ x(A) µ(dx)
--   - reading: "(i) either the constrained problem is value-eliminating; (ii) or …" → if the problem is not value-eliminating then (ii); reason: the disjunction states that (ii) holds whenever (i) fails
--   - reading: Blackwell dominance, "strictly dominated" → BlackwellLE (the convex order of bounded lsc convex tests); strictly: ν⋆ ⪯ ν_KG and not ν_KG ⪯ ν⋆; reason: the Blackwell order of Section 4.1.1
--   - encoding: finite Ω → a Fintype Ω with the discrete topology; reason: same spaces
--   - reading: "any f" → f bounded upper semicontinuous; reason: the objective class of Section 2
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Proposition 4, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs
import Definitions.hex_17.hex_21.Def_StochOptCoupling_BayesPlausible
import Definitions.hex_40.hex_d0.Def_StochOptCoupling_ConstrainedDesign

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

/-- **Proposition 4 (Constrained vs. KG Signals)** (arXiv:2603.11448v1, Proposition 4, p. 29;
corrected: `(Φ(Ps), Ps)` regular). Let `Ω` be finite, `X = Δ(Ω)`, `Ps` a regular, composition-closed
set of martingale kernels such that `Φ(Ps)` admits continuous approximations from below, and `f` bounded
upper semicontinuous. If the constrained problem is not value-eliminating, then at every prior `x` where
the unconstrained (KG) optimal signal `ν_KG` is unique, no constrained-optimal `ν⋆` is strictly
Blackwell-dominated by `ν_KG`, and when `|Ω| = 2` every constrained-optimal `ν⋆` weakly
Blackwell-dominates `ν_KG`. -/
theorem proposition_4 {Ω : Type*} [Fintype Ω] [TopologicalSpace Ω] [DiscreteTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [BorelSpace (ProbabilityMeasure Ω)]
    (Ps : Set (Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω)))
    (hreg : IsRegularKernelSet Ps) (hmart : Ps ⊆ martingaleKernels) (hcomp : CompositionClosed Ps)
    (happrox : AdmitsContApproxBelow (Phi Ps))
    (f : ProbabilityMeasure Ω → ℝ) (hf : IsBddUSC f) :
    ¬ IsValueEliminating Ps f →
      ∀ x : ProbabilityMeasure Ω, (∃! νKG, IsConstrainedOptimal martingaleKernels f x νKG) →
        ∀ νKG, IsConstrainedOptimal martingaleKernels f x νKG →
          ∀ νs, IsConstrainedOptimal Ps f x νs →
            ¬ (BlackwellLE νs νKG ∧ ¬ BlackwellLE νKG νs) ∧
              (Fintype.card Ω = 2 → BlackwellLE νKG νs) := by sorry

end StochOptCoupling
