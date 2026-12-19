-- Prove2me | Theorems.hex_c1.hex_b6.Thm_DecompCommonAgency_corollary_3
-- name    : DecompCommonAgency.corollary_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:52.001545+00:00
-- url     : https://prove2.me/theorems/c1b6ee7d-5980-52d4-9d96-6081229e15af
-- title:
--   Corollary 3 -- all but one singleton range yields a PBE
-- statement:
--   If all but one principal have singleton mechanism ranges, every mutually P1-optimal profile admits a PBE with those ranges.
--   Differences from the source:
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: the corollary uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Corollary 3, p. 12 (PDF 14)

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

theorem corollary_3 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hopt : MutuallyP1Optimal m φ) (hsingle : AllButOneSingleton φ) :
    ∃ σ : AgentStrategy ι T O, IsPBE m (rangeProfile m.type_nonempty φ) σ := by sorry

end DecompCommonAgency
