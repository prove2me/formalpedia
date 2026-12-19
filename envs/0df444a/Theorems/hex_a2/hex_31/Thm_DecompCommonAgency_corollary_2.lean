-- Prove2me | Theorems.hex_a2.hex_31.Thm_DecompCommonAgency_corollary_2
-- name    : DecompCommonAgency.corollary_2
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:43.075632+00:00
-- url     : https://prove2.me/theorems/a23108b2-ba67-58e3-809d-b17fe34b43e3
-- title:
--   Corollary 2 -- additive separability yields a PBE
-- statement:
--   Under additive separability, every mutually P1-optimal mechanism profile admits a PBE with its range menus.
--   Differences from the source:
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: the corollary uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Corollary 2, p. 11 (PDF 13)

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

theorem corollary_2 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hsep : AdditivelySeparable m) (hopt : MutuallyP1Optimal m φ) :
    ∃ σ : AgentStrategy ι T O, IsPBE m (rangeProfile m.type_nonempty φ) σ := by sorry

end DecompCommonAgency
