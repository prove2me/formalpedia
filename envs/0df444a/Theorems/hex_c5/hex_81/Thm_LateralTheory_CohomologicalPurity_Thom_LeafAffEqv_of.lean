-- Prove2me | Theorems.hex_c5.hex_81.Thm_LateralTheory_CohomologicalPurity_Thom_LeafAffEqv_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafAffEqv_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:24.344174+00:00
-- url     : https://prove2.me/theorems/c581a2ca-70fc-5249-8594-b568f398ff15
-- title:
--   Thom: Leaf Aff Eqv of
-- statement:
--   The Thom construction uses the Leaf Aff Eqv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAffEqvPf.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAffEqvPf.lean#L57-L60

import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
import Definitions.hex_4e.hex_4a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAffEqvPf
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

theorem LateralTheory.CohomologicalPurity.Thom.LeafAffEqv_of : LeafAffEqv := by sorry
