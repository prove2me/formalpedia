-- Prove2me | Theorems.hex_53.hex_90.Thm_DecompCommonAgency_proposition_13
-- name    : DecompCommonAgency.proposition_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:00.812002+00:00
-- url     : https://prove2.me/theorems/53909f15-282e-55ee-8b49-980d7177f65d
-- title:
--   Proposition 13 -- representing finite-cardinality PBE menus
-- statement:
--   Every pure-strategy PBE satisfying `card(M_i) <= card(O_{-i})` has optimal extended mechanisms whose ranges equal the original menus for every principal.
--   Differences from the source:
--   - encoding: cardinalities may be infinite -> cardinal comparison is used; reason: preserves the source's unrestricted outcome spaces.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 13 uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Proposition 13, p. 27 (PDF 29)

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

theorem proposition_13 {ι : Type uι} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [(i : ι) → Nonempty (RivalProfile O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O)
    (hpbe : IsGeneralPBE G M σ) (hpure : IsPureAgentStrategy σ)
    (hcard : ∀ i, MenuCardLE M i) :
    ∃ φstar : (i : ι) → ExtendedMechanism T O i,
      (∀ i, extendedRange (φstar i) = (M i).carrier) ∧
      ∀ i, ExtendedICOnSupport G M σ i (φstar i) ∧
        GeneralPayoffIntegrable G σ M i ∧
        ∀ ψ : ExtendedMechanism T O i,
          ExtendedICOnSupport G M σ i ψ →
          GeneralPayoffIntegrable G σ
            (replaceMenu M i (extendedRangeMenu G.type_nonempty inferInstance ψ)) i →
          generalValue G σ
              (replaceMenu M i (extendedRangeMenu G.type_nonempty inferInstance ψ)) i ≤
            generalValue G σ M i := by sorry

end DecompCommonAgency
