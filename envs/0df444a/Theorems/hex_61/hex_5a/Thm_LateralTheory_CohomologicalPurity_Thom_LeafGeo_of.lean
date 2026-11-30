-- Prove2me | Theorems.hex_61.hex_5a.Thm_LateralTheory_CohomologicalPurity_Thom_LeafGeo_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafGeo_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:41.281325+00:00
-- url     : https://prove2.me/theorems/615af1ef-abd9-540c-9862-f30babd7d438
-- title:
--   Thom: Leaf Geo of
-- statement:
--   The Thom construction uses the Leaf Geo of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGeoPf.lean#L110-L111

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf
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

theorem LateralTheory.CohomologicalPurity.Thom.LeafGeo_of : LeafGeo := by sorry
