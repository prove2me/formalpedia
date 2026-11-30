-- Prove2me | Theorems.hex_d8.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_span_forms_eq
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.span_forms_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:12:39.324216+00:00
-- url     : https://prove2.me/theorems/d85c0739-cab7-4adb-af4d-33f5dfee45d1
-- title:
--   I1: span forms eq
-- statement:
--   The I1 construction uses the span forms eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L171-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L171-L181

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

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.span_forms_eq {P : Ideal (MRingOver F ι)}
    (hP : P.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) :
    P = Ideal.span {x | x ∈ P ∧ ∃ d, x ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) d} := by sorry
