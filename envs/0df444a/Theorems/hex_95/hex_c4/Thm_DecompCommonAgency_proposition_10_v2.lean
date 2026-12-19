-- Prove2me | Theorems.hex_95.hex_c4.Thm_DecompCommonAgency_proposition_10_v2
-- name    : DecompCommonAgency.proposition_10_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:59:51.359786+00:00
-- url     : https://prove2.me/theorems/95c47ce4-3f85-5c2c-ab7b-97685897c3bb
-- title:
--   Proposition 10 -- P3 and P3-prime decompositions
-- statement:
--   **Proposition 10.** Consider the model with payoff interdependence, with outcome spaces that are second-countable $T_1$ spaces whose open sets are measurable (for instance compact metric spaces with their Borel σ-algebras), and an agent strategy $\sigma$ that is optimal at every menu profile. Call $(M,\sigma)$ a PBE if equilibrium payoffs are well-defined expectations and no principal gains from a deviation to a menu whose payoff is a well-defined expectation. Then $\varphi^*$ yields a PBE with menus $(\varphi^*_1(T),\dots,\varphi^*_n(T))$ if either
--
--   1. the agent's strategy is pure and satisfies (IIA-1), and every $\varphi^*_i$ solves (P3); or
--   2. the agent's strategy satisfies (IIA-2), every $\varphi^*_i$ solves (P3'), (MEN) holds, the agent's utility is bounded, and the principals' payoffs at the menus $(\varphi^*_1(T),\dots,\varphi^*_n(T))$ are well-defined expectations.
--
--   Differences from the source:
--   - encoding: stochastic mechanisms and conditional expectations are informal -> probability-measure and integrability predicates are explicit; reason: fixes their mathematical domains.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 10 uses only pointwise utility comparisons, so every source instance specializes.
--   - reading: a deviation is unprofitable -> unprofitable whenever its payoff is a well-defined (integrable) expectation (IsGeneralPBE_v2); reason: (P3) and (P3') compare only competitors with integrable payoffs, so they give no information about a deviation whose payoff is not an expectation; the superseded statement required every deviation payoff to be integrable, which fails e.g. when the type space carries the trivial σ-algebra.
--   - reading: "O_i is compact" -> O_i is a second-countable T1 space whose open sets are measurable; reason: a point mass must be supported on its point (used with (IIA-1)), and a lottery must be carried by its support and split into the fibres over principal i's outcome (used with (IIA-2)); both hold for compact metric spaces with Borel σ-algebras.
--   - reading: in route 2 the utility V is continuous on a compact space and payoffs are expectations -> the agent's utility is bounded and the equilibrium payoffs are integrable; reason: boundedness makes the expected indirect utility of every lottery finite, so that the stochastic mechanism induced by a deviation is incentive compatible in the sense of (P3'); (MEN) is an inequality between integrals and does not by itself make the equilibrium payoff integrable.
--
--   **Formalization Note.** This statement supersedes `DecompCommonAgency.proposition_10`, which was disproved in its first route by a type space with the trivial σ-algebra, where a deviation payoff is not integrable.
-- source:
--   arXiv:2604.23971v1, Proposition 10, p. 25 (PDF 27)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel
import Definitions.hex_91.hex_8b.Def_DecompCommonAgency_GeneralModel_v2

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

/-- **Proposition 10** (arXiv:2604.23971v1, p. 25): with payoff interdependence, `φ*` yields a PBE
if either (1) the agent's strategy is pure and satisfies `(IIA-1)` and each `φ*_i` solves `(P3)`,
or (2) the agent's strategy satisfies `(IIA-2)`, each `φ*_i` solves `(P3')`, and `(MEN)` holds.

**Formalization Note** The equilibrium notion is `IsGeneralPBE_v2`: equilibrium payoffs are
genuine expectations and no deviation whose payoff is a genuine expectation is profitable.
Outcome spaces are second-countable `T1` spaces whose open sets are measurable (e.g. compact
metric spaces with their Borel σ-algebras). In (2) the agent's utility is bounded and the
equilibrium payoffs are assumed integrable. This supersedes `DecompCommonAgency.proposition_10`. -/
theorem proposition_10_v2 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [∀ i, T1Space (O i)] [∀ i, SecondCountableTopology (O i)] [∀ i, OpensMeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (i : ι) → T → O i)
    (hoptimal : GeneralAgentOptimal G σ) :
    ((IsPureAgentStrategy σ → IIA1 σ → (∀ i, P3Optimal G σ φstar i (φstar i)) →
      IsGeneralPBE_v2 G (rangeProfile G.type_nonempty φstar) σ) ∧
     (IIA2 σ → (∀ i, P3PrimeOptimal G σ φstar i) → MEN G σ φstar →
      (∃ B : ℝ, ∀ o t, |G.agentUtility o t| ≤ B) →
      (∀ i, GeneralPayoffIntegrable G σ (rangeProfile G.type_nonempty φstar) i) →
      IsGeneralPBE_v2 G (rangeProfile G.type_nonempty φstar) σ)) := by sorry

end DecompCommonAgency
