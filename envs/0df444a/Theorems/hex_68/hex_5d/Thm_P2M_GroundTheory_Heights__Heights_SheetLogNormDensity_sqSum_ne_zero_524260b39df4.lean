-- Prove2me | Theorems.hex_68.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_sqSum_ne_zero_524260b39df4
-- name    : P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_sqSum_ne_zero_524260b39df4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:40.529282+00:00
-- url     : https://prove2.me/theorems/685d3c7b-eb13-4729-8b31-f79b9621001e
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Log Norm Density sq Sum ne zero 524260b39df4: P2 M Ground Theory Heights  Heights Sheet Log Norm Density sq Sum ne zero 524260b39df4
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Log Norm Density sq Sum ne zero 524260b39df4 construction uses the P2 M Ground Theory Heights  Heights Sheet Log Norm Density sq Sum ne zero 524260b39df4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetLogNormDens.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetLogNormDens.lean#L24-L27

import Mathlib
import Definitions.hex_08.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetLogNormDens
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_34.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PTorusInvLevi
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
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
open Matrix ComplexSets
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi
noncomputable section
open GroundTheory.Heights₂.Heights.SheetLogNormDensity

theorem P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_sqSum_ne_zero_524260b39df4 {m : ℕ} {w : Fin m → ℂ} (hw : w ≠ 0) : sqSum w ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetLogNormDensity».«sqSum_ne_zero» := P2M_GroundTheory_Heights__Heights_SheetLogNormDensity_sqSum_ne_zero_524260b39df4
