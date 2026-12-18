-- Prove2me | Theorems.hex_d1.hex_e5.Thm_StochOptCoupling_corollary_4
-- name    : StochOptCoupling.corollary_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:05.810768+00:00
-- url     : https://prove2.me/theorems/d1e5ac0a-933a-5182-9566-fa7b172012eb
-- title:
--   Corollary 4 — Bayes-plausible consistent pairs: three equivalent descriptions; the Blackwell order is the weakest Bayes-plausible Blackwell-consistent order
-- statement:
--   Let $\Omega$ be compact Polish and $X=\Delta(\Omega)$. For every regular pair $(C,\mathcal P)$ the following are equivalent:
--
--   (a) $\preceq_C=\preceq^{\mathcal P}$ and this order is Bayes-plausible.
--   (b) $C$ is max-closed and contains every bounded lower semicontinuous convex function, and $\mathcal P=\Psi(C)$.
--   (c) $\mathcal P$ is a composition-closed set of martingale kernels, and $C=\Phi(\mathcal P)$.
--
--   In particular, every Bayes-plausible Blackwell-consistent order strengthens the Blackwell order: $\mu\preceq\nu$ implies that $\nu$ Blackwell-dominates $\mu$. The Blackwell order is itself Bayes-plausible and Blackwell-consistent, so it is the weakest such order.
--
--   Differences from the source:
--   - encoding: X = Δ(Ω) with its Borel σ-algebra → ProbabilityMeasure Ω with Mathlib's σ-algebra and the instance binder [BorelSpace (ProbabilityMeasure Ω)]; reason: Mathlib does not yet record that the evaluation σ-algebra on Δ(Ω) is the Borel σ-algebra of the weak topology; this holds for every Polish Ω, so the binder excludes no case
--   - encoding: equal barycenters (Pettis integral of the identity on Δ(Ω)), martingale kernels → ∫ x(A) µ(dx) = ∫ x(A) ν(dx) for every measurable A ⊆ Ω; ∫ y(A) P(dy|x) = x(A) for every x and A; reason: the Pettis integral of the identity is the measure A ↦ ∫ x(A) µ(dx)
--   - reading: "all convex functions" → all bounded lower semicontinuous convex functions on Δ(Ω) (convexTests); reason: the test functions of Section 4 lie in C₀
--   - reading: "For any pair (C, P)" → for every regular pair; reason: the section imposes regularity throughout unless stated otherwise (p. 23)
--   - reading: "In particular … strengthens the Blackwell order, and the Blackwell order is the weakest such order" → every Bayes-plausible Blackwell-consistent R satisfies R µ ν → BlackwellLE µ ν; and BlackwellLE is Blackwell-consistent and Bayes-plausible; reason: "weakest such order" means the Blackwell order belongs to the class and is implied by every member
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Corollary 4, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs
import Definitions.hex_17.hex_21.Def_StochOptCoupling_BayesPlausible

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

/-- **Corollary 4** (arXiv:2603.11448v1, Corollary 4, p. 27). Let `Ω` be a compact Polish state space
and `X = Δ(Ω)`. For every regular pair `(C, Ps)` the following are equivalent:
(a) `⪯_C = ⪯^Ps` and this order is Bayes-plausible;
(b) `C` is a max-closed superset of all (bounded lower semicontinuous) convex functions and
`Ps = Ψ(C)`;
(c) `Ps` is a composition-closed subset of the martingale kernels and `C = Φ(Ps)`.
In particular, every Bayes-plausible and Blackwell-consistent order strengthens the Blackwell order,
and the Blackwell order is itself Bayes-plausible and Blackwell-consistent (so it is the weakest such
order). The measurable structure of `Δ(Ω)` is assumed to be its Borel σ-algebra. -/
theorem corollary_4 {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [BorelSpace (ProbabilityMeasure Ω)] :
    (∀ (C : Set (ProbabilityMeasure Ω → ℝ))
        (Ps : Set (Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω))),
      IsRegularPair C Ps →
        List.TFAE
          [IsBlackwellConsistentPair C Ps ∧ IsBayesPlausible (ValueLE C),
           MaxClosed C ∧ convexTests ⊆ C ∧ Ps = Psi C,
           CompositionClosed Ps ∧ Ps ⊆ martingaleKernels ∧ C = Phi Ps]) ∧
    (∀ R : ProbabilityMeasure (ProbabilityMeasure Ω) → ProbabilityMeasure (ProbabilityMeasure Ω) → Prop,
      IsBlackwellConsistent R → IsBayesPlausible R → ∀ μ ν, R μ ν → BlackwellLE μ ν) ∧
    IsBlackwellConsistent (BlackwellLE (Ω := Ω)) ∧ IsBayesPlausible (BlackwellLE (Ω := Ω)) := by sorry

end StochOptCoupling
