-- Prove2me | Theorems.hex_99.hex_2b.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocCutAll_goal_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafLocCutAll.goal_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:08.203137+00:00
-- url     : https://prove2.me/theorems/992bbc58-57c5-4f80-a7ab-557d2c353b42
-- title:
--   Leaf Loc Cut All: goal of
-- statement:
--   The Leaf Loc Cut All construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocCutAug.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocCutAug.lean#L27-L28

import Definitions.hex_7b.hex_d3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCut
import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Theorems.hex_5e.hex_3c.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafLocCutAll.goal_of (hb : EtaleLocBase) (hq : LeafQisLocal) (hl : LeafAugLocal) : LeafLoc := by sorry
