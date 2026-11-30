-- Prove2me | Theorems.hex_ad.hex_6d.Thm_LateralTheory_CohomologicalPurity_Thom_leafPBInvSp
-- name    : LateralTheory.CohomologicalPurity.Thom.leafPBInvSp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:20.59829+00:00
-- url     : https://prove2.me/theorems/ad6d73e7-36d2-5c54-b9ee-0df0c09c23f1
-- title:
--   Thom: leaf PBInv Sp
-- statement:
--   The Thom construction uses the leaf PBInv Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBPf.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBPf.lean#L34-L39

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.leafPBInvSp : LeafPBInvSp := by sorry
