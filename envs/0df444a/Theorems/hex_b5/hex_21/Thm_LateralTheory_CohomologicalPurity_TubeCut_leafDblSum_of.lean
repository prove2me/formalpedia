-- Prove2me | Theorems.hex_b5.hex_21.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDblSum_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.leafDblSum_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:27.109269+00:00
-- url     : https://prove2.me/theorems/b5212f19-6258-58ad-b208-01856cc0dd6b
-- title:
--   Tube Cut: leaf Dbl Sum of
-- statement:
--   The Tube Cut construction uses the leaf Dbl Sum of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsSumPfR.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsSumPfR.lean#L75-L76

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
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

theorem LateralTheory.CohomologicalPurity.TubeCut.leafDblSum_of (hP : LeafPbSum) : LeafDblSum := by sorry
