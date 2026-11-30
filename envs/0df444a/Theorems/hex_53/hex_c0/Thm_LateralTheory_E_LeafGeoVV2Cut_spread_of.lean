-- Prove2me | Theorems.hex_53.hex_c0.Thm_LateralTheory_E_LeafGeoVV2Cut_spread_of
-- name    : LateralTheory.E.LeafGeoVV2Cut.spread_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:18.897222+00:00
-- url     : https://prove2.me/theorems/53c0d0e3-0625-4f5d-94df-05a3c8cdb31a
-- title:
--   Leaf Geo VV2 Cut: spread of
-- statement:
--   The Leaf Geo VV2 Cut construction uses the spread of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveThroughGenericPointSpreadsToSmoothProperFamily2.lean#L62-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveThroughGenericPointSpreadsToSmoothProperFamily2.lean#L62-L81

import Definitions.hex_15.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadVCut
import Definitions.hex_1f.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_CurveThroughGenericPointSpreadsToSmoothProperFamily2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGeoVCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafGeoVV2Cut

theorem LateralTheory.E.LeafGeoVV2Cut.spread_of (hD : LeafDescendQF) (hB : LateralTheory.E.LeafSpreadVCut.LeafCloseB) (hE : LeafExtendZMT) :
    CurveThroughGenericPointSpreadsToSmoothProperFamily := by sorry
