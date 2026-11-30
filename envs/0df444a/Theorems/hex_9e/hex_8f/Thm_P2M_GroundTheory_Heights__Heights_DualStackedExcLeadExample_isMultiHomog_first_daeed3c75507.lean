-- Prove2me | Theorems.hex_9e.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_isMultiHomog_first_daeed3c75507
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_isMultiHomog_first_daeed3c75507
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:30:20.921052+00:00
-- url     : https://prove2.me/theorems/9e8ff9bf-d70a-5377-b351-52cf61c24c75
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example is Multi Homog first daeed3c75507: P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example is Multi Homog first daeed3c75507
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example is Multi Homog first daeed3c75507 construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example is Multi Homog first daeed3c75507 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLead.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLead.lean#L51-L64

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcLeadExample

theorem P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_isMultiHomog_first_daeed3c75507 {T : Type} [Fintype T] (t : T) :
    IsMultiHomog (graphFirst t : MRing (stackedBlocks T)) (bidegree 1 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedExcLeadExample».«isMultiHomog_first» := P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_isMultiHomog_first_daeed3c75507
