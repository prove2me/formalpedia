-- Prove2me | Theorems.hex_4f.hex_13.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AI_I1_sup_span_inf_eq__af470d6d669c
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AI_I1_sup_span_inf_eq__af470d6d669c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:56:10.000252+00:00
-- url     : https://prove2.me/theorems/4f138d68-78a5-41c9-a04f-a2bb0857dd19
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AI I1 sup span inf eq  af470d6d669c: P2 M Reciprocity Theory Chart Restriction G AI I1 sup span inf eq  af470d6d669c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AI I1 sup span inf eq  af470d6d669c construction uses the P2 M Reciprocity Theory Chart Restriction G AI I1 sup span inf eq  af470d6d669c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L17-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L17-L53

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_ReciprocityTheory_ChartRestriction_G_AI_I1_sup_span_inf_eq__af470d6d669c {I : Ideal (MRingOver F ι)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) {g : MRingOver F ι}
    {δ : K → ℕ} (hg : g ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) δ) {d : K → ℕ} (hd : δ ≤ d) :
    weightedHomogeneousSubmodule F (mw (ι := ι)) d ⊓ (I ⊔ Ideal.span {g}).restrictScalars F =
      (weightedHomogeneousSubmodule F (mw (ι := ι)) d ⊓ I.restrictScalars F) ⊔
        (weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ)).map (LinearMap.mulLeft F g) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AI».«I1».«sup_span_inf_eq'» := P2M_ReciprocityTheory_ChartRestriction_G_AI_I1_sup_span_inf_eq__af470d6d669c
