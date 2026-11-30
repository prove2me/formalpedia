-- Prove2me | Theorems.hex_d9.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_spherePoint_13b5ab104894
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_spherePoint_13b5ab104894
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:01.006269+00:00
-- url     : https://prove2.me/theorems/d9664713-0283-5a61-b8ef-820e3cf01382
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles continuous sphere Point 13b5ab104894: P2 M Ground Theory Heights  Heights Flag Bundles continuous sphere Point 13b5ab104894
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles continuous sphere Point 13b5ab104894 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles continuous sphere Point 13b5ab104894 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L23-L25

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_spherePoint_13b5ab104894 : Continuous (fun q : ℝ × ℝ => spherePoint q.1 q.2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«continuous_spherePoint» := P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_spherePoint_13b5ab104894
