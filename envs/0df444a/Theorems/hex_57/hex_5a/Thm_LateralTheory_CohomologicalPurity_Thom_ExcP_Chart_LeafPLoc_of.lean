-- Prove2me | Theorems.hex_57.hex_5a.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_LeafPLoc_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafPLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:57.540431+00:00
-- url     : https://prove2.me/theorems/575ac44f-2c73-56ba-99ce-3eb7486544f9
-- title:
--   Chart: Leaf PLoc of
-- statement:
--   The Chart construction uses the Leaf PLoc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPLocPf.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPLocPf.lean#L64-L81

import Definitions.hex_72.hex_3e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPfB
import Definitions.hex_1a.hex_cf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPLocPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafPLoc_of : LeafPLoc := by sorry
