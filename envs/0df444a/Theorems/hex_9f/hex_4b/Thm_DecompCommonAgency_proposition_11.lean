-- Prove2me | Theorems.hex_9f.hex_4b.Thm_DecompCommonAgency_proposition_11
-- name    : DecompCommonAgency.proposition_11
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:57.428819+00:00
-- url     : https://prove2.me/theorems/9f4bea56-4b6e-5d84-bd27-9e3cb3db1664
-- title:
--   Proposition 11 -- recovering P4 mechanisms from PBE
-- statement:
--   A pure IIA-1 PBE contains range-subset mechanisms solving `(P4)`; under IIA-2 and condition (3), the analogous mixed-strategy conclusion holds.
--   Differences from the source:
--   - encoding: conditional distributions in condition (3) are informal -> an explicit regular conditional system is supplied; reason: makes every conditional integral defined.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 11 uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Proposition 11, p. 26 (PDF 28)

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

theorem proposition_11 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O)
    (hpbe : IsGeneralPBE G M σ) :
    ((IsPureAgentStrategy σ → IIA1 σ →
      ∃ φstar : (i : ι) → T → O i,
        (∀ i, (rangeMenu G.type_nonempty (φstar i)).carrier ⊆ (M i).carrier) ∧
        ∀ i, P4Optimal G σ M i (φstar i)) ∧
     (IIA2 σ → ∀ C : ConditionalSystem σ, MixedAlignment G σ M C →
      ∃ φstar : (i : ι) → T → O i,
        (∀ i, (rangeMenu G.type_nonempty (φstar i)).carrier ⊆ (M i).carrier) ∧
        ∀ i, P4Optimal G σ M i (φstar i))) := by sorry

end DecompCommonAgency
