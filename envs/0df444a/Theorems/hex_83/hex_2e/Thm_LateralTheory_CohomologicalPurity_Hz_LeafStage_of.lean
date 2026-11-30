-- Prove2me | Theorems.hex_83.hex_2e.Thm_LateralTheory_CohomologicalPurity_Hz_LeafStage_of
-- name    : LateralTheory.CohomologicalPurity.Hz.LeafStage_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:31.322354+00:00
-- url     : https://prove2.me/theorems/832e6791-f05a-5eb9-90d2-6c1acda7feac
-- title:
--   Hz: Leaf Stage of
-- statement:
--   The Hz construction uses the Leaf Stage of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStagePf.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStagePf.lean#L80-L81

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_fa.hex_4c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStagePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.LeafStage_of : LeafStage := by sorry
