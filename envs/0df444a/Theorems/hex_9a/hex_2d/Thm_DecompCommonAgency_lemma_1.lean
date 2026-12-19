-- Prove2me | Theorems.hex_9a.hex_2d.Thm_DecompCommonAgency_lemma_1
-- name    : DecompCommonAgency.lemma_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:20.887065+00:00
-- url     : https://prove2.me/theorems/9a2dc9a7-c813-59fe-87af-371d48b22b33
-- title:
--   Lemma 1 -- a P1 solution is supported by an agent-optimal strategy
-- statement:
--   For any principal and rival menus, a solution of `(P1-M_{-i})` admits complete agent behavior satisfying Condition 1 for which the solution's range is a best-response menu.
--   Differences from the source:
--   - encoding: informal expectations and maxima -> explicit integrability and attained-maximum guards; reason: this prevents vacuity in Lean.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Lemma 1 uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Lemma 1, p. 8 (PDF 10)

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

theorem lemma_1 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (i : ι) (M : MenuProfile ι O) (φ : T → O i)
    (hφ : P1Optimal m i M φ) :
    ∃ σ : AgentStrategy ι T O,
      AgentOptimal m σ ∧ IsMenuBestResponse m σ M i (rangeMenu m.type_nonempty φ) := by sorry

end DecompCommonAgency
