-- Prove2me | Theorems.hex_81.hex_69.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafPrdRing_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafPrdRing_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:26.609363+00:00
-- url     : https://prove2.me/theorems/8169cfdf-f7fc-5f1f-ac1f-27063bc58046
-- title:
--   Tube Cut: Leaf Prd Ring of
-- statement:
--   The Tube Cut construction uses the Leaf Prd Ring of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L153-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L153-L225

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafPrdRing_of (hQ : LeafQuot) (hIE : LeafIndExc) (hT : LeafThom) (hPA : LeafPrdAff) (hAN : LeafActNat) :
    LeafPrdRing := by sorry
