-- Prove2me | Theorems.hex_87.hex_ec.Thm_LateralTheory_E_LeafGeoVV2Cut_geoV_of
-- name    : LateralTheory.E.LeafGeoVV2Cut.geoV_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:22.239225+00:00
-- url     : https://prove2.me/theorems/87ecc963-9546-5ac8-8994-b284dd2d08c9
-- title:
--   Leaf Geo VV2 Cut: geo V of
-- statement:
--   The Leaf Geo VV2 Cut construction uses the geo V of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveThroughGenericPointSpreadsToSmoothProperFamily2.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveThroughGenericPointSpreadsToSmoothProperFamily2.lean#L83-L100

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

theorem LateralTheory.E.LeafGeoVV2Cut.geoV_of (hC : LeafCurveV) (hS : CurveThroughGenericPointSpreadsToSmoothProperFamily) : LateralTheory.E.LeafGeoCut.LeafGeoV := by sorry
