-- Prove2me | Theorems.hex_67.hex_07.Thm_DecompCommonAgency_proposition_10
-- name    : DecompCommonAgency.proposition_10
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:26.048676+00:00
-- url     : https://prove2.me/theorems/670746c7-b966-5240-ba13-375410052878
-- title:
--   Proposition 10 -- P3 and P3-prime decompositions
-- statement:
--   Both alternatives hold: pure agent behavior with `(IIA-1)` and mutually optimal `(P3)` rules yields a PBE; mixed behavior with `(IIA-2)`, `(P3')`, and `(MEN)` does likewise.
--   Differences from the source:
--   - encoding: stochastic mechanisms and conditional expectations are informal -> probability-measure and integrability predicates are explicit; reason: fixes their mathematical domains.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 10 uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Proposition 10, p. 25 (PDF 27)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem proposition_10 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (i : ι) → T → O i)
    (hoptimal : GeneralAgentOptimal G σ) :
    ((IsPureAgentStrategy σ → IIA1 σ → (∀ i, P3Optimal G σ φstar i (φstar i)) →
      IsGeneralPBE G (rangeProfile G.type_nonempty φstar) σ) ∧
     (IIA2 σ → (∀ i, P3PrimeOptimal G σ φstar i) → MEN G σ φstar →
      IsGeneralPBE G (rangeProfile G.type_nonempty φstar) σ)) := by sorry

end DecompCommonAgency
