-- Prove2me | Theorems.hex_a5.hex_cb.Thm_LateralTheory_CohomologicalPurity_Thom_LeafRepVec_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafRepVec_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:01.129917+00:00
-- url     : https://prove2.me/theorems/a5cba0a3-e192-57b1-bb41-71998025da24
-- title:
--   Thom: Leaf Rep Vec of
-- statement:
--   The Thom construction uses the Leaf Rep Vec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRep0OfVec.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRep0OfVec.lean#L66-L80

import Definitions.hex_bb.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRepPf
import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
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

theorem LateralTheory.CohomologicalPurity.Thom.LeafRepVec_of (hP : LeafRepPt) : LeafRepVec := by sorry
