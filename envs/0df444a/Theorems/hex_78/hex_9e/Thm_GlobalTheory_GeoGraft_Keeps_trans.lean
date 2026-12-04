-- Prove2me | Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
-- name    : GlobalTheory.GeoGraft.Keeps.trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:03:31.025603+00:00
-- url     : https://prove2.me/theorems/789e6fc5-59ff-592a-a220-d20319de8ca7
-- title:
--   Keeps: trans
-- statement:
--   The Keeps construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GeoTiedPGraft.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GeoTiedPGraft.lean#L28-L31

import Mathlib
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeoTiedPGraft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField
open GlobalTheory GlobalTheory.GeoGraft
variable {D : D7}

theorem GlobalTheory.GeoGraft.Keeps.trans {X Y Z : DivX D} (h : Keeps X Y) (h' : Keeps Y Z) : Keeps X Z := by sorry
