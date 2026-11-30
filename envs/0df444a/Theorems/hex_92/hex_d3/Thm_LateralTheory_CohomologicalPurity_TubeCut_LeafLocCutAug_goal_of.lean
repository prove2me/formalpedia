-- Prove2me | Theorems.hex_92.hex_d3.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocCutAug_goal_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafLocCutAug.goal_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:26.549128+00:00
-- url     : https://prove2.me/theorems/92d3b742-abd1-5101-88c0-b952e7332b63
-- title:
--   Leaf Loc Cut Aug: goal of
-- statement:
--   The Leaf Loc Cut Aug construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocCutAug.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocCutAug.lean#L23-L25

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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafLocCutAug.goal_of (hq : LeafQisLocal) (hl : LeafAugLocal) : EtaleLocAug := by sorry
