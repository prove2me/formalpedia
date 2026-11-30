-- Prove2me | Theorems.hex_64.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_isRelevant_linPrime_7d17759adae1
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_isRelevant_linPrime_7d17759adae1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:45:03.168318+00:00
-- url     : https://prove2.me/theorems/646bddb5-b561-473f-8f5b-be00fef09c78
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric is Relevant lin Prime 7d17759adae1: P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric is Relevant lin Pr
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric is Relevant lin Prime 7d17759adae1 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric is Relevant lin Prime 7d17759adae1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L41-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L41-L63

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_b8.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalSecondGeometric
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_isRelevant_linPrime_7d17759adae1 {n : ℕ} {α : T → k} {M : T → Fin (n + 1) → k}
    (hα : Submodule.span ℤ (Set.range α) = ⊤) (hM : LinFormsIndep M) : IsRelevant (linPrime α M) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalSecondGeometric».«isRelevant_linPrime» := P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_isRelevant_linPrime_7d17759adae1
