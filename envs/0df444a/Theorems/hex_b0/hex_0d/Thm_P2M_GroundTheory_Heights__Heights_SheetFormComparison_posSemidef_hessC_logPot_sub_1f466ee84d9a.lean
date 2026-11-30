-- Prove2me | Theorems.hex_b0.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_posSemidef_hessC_logPot_sub_1f466ee84d9a
-- name    : P2M_GroundTheory_Heights__Heights_SheetFormComparison_posSemidef_hessC_logPot_sub_1f466ee84d9a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:18:35.755832+00:00
-- url     : https://prove2.me/theorems/b00dd9c6-69af-5956-bd9c-7c798402a93a
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Form Comparison pos Semidef hess C log Pot sub 1f466ee84d9a: P2 M Ground Theory Heights  Heights Sheet Form Comparison pos Semidef hess C log Pot sub 1f466ee8
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Form Comparison pos Semidef hess C log Pot sub 1f466ee84d9a construction uses the P2 M Ground Theory Heights  Heights Sheet Form Comparison pos Semidef hess C log Pot sub 1f466ee84d9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L29-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L29-L90

import Mathlib
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_3d.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PlaneIdealTwoOne
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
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
open Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SheetFormComparison

theorem P2M_GroundTheory_Heights__Heights_SheetFormComparison_posSemidef_hessC_logPot_sub_1f466ee84d9a {N : ℕ} {z : Fin N → ℂ} (hz : ‖z‖ ≤ 1) :
    ((((1 + N : ℝ) ^ 2 : ℝ) : ℂ) • hessC (HilbertSamuel.ProjFS.logPot (N := N)) z - 1).PosSemidef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetFormComparison».«posSemidef_hessC_logPot_sub» := P2M_GroundTheory_Heights__Heights_SheetFormComparison_posSemidef_hessC_logPot_sub_1f466ee84d9a
