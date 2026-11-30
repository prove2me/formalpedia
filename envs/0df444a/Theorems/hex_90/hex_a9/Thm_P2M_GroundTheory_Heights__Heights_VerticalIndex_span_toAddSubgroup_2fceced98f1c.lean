-- Prove2me | Theorems.hex_90.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_VerticalIndex_span_toAddSubgroup_2fceced98f1c
-- name    : P2M_GroundTheory_Heights__Heights_VerticalIndex_span_toAddSubgroup_2fceced98f1c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:08.665292+00:00
-- url     : https://prove2.me/theorems/90a9ed80-b304-462a-b75a-fba517e395f3
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Index span to Add Subgroup 2fceced98f1c: P2 M Ground Theory Heights  Heights Vertical Index span to Add Subgroup 2fceced98f1c
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Index span to Add Subgroup 2fceced98f1c construction uses the P2 M Ground Theory Heights  Heights Vertical Index span to Add Subgroup 2fceced98f1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertRIndex.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertRIndex.lean#L23-L32

import Mathlib
import Definitions.hex_9d.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertRIndexSteps
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertRIndex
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalIndex
variable {T : Type} [Fintype T] {K' : Type} [Field K']
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_VerticalIndex_span_toAddSubgroup_2fceced98f1c (y : (Σ _ : Unit, T) → K') (x : K') :
    (Submodule.span (curveRing y) {x}).toAddSubgroup = curveMul y x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalIndex».«span_toAddSubgroup» := P2M_GroundTheory_Heights__Heights_VerticalIndex_span_toAddSubgroup_2fceced98f1c
