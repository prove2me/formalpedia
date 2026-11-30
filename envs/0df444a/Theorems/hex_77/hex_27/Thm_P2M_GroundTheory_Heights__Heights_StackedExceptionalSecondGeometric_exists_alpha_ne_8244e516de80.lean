-- Prove2me | Theorems.hex_77.hex_27.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_exists_alpha_ne_8244e516de80
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_exists_alpha_ne_8244e516de80
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:42:19.478285+00:00
-- url     : https://prove2.me/theorems/7727aa27-f589-5396-925d-c63edc50f319
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric exists alpha ne 8244e516de80: P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric exists alpha ne 8244e516
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric exists alpha ne 8244e516de80 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Second Geometric exists alpha ne 8244e516de80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcGeoSecond.lean#L34-L39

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
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_exists_alpha_ne_8244e516de80 {α : T → k} (hα : Submodule.span ℤ (Set.range α) = ⊤) : ∃ s, α s ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalSecondGeometric».«exists_alpha_ne» := P2M_GroundTheory_Heights__Heights_StackedExceptionalSecondGeometric_exists_alpha_ne_8244e516de80
