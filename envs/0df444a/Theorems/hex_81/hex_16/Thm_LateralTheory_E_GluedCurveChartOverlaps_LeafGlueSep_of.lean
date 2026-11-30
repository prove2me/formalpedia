-- Prove2me | Theorems.hex_81.hex_16.Thm_LateralTheory_E_GluedCurveChartOverlaps_LeafGlueSep_of
-- name    : LateralTheory.E.GluedCurveChartOverlaps.LeafGlueSep_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:38:36.379427+00:00
-- url     : https://prove2.me/theorems/81166328-0ef1-5735-834e-42ff21615c33
-- title:
--   Glued Curve Chart Overlaps: Leaf Glue Sep of
-- statement:
--   The Glued Curve Chart Overlaps construction uses the Leaf Glue Sep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpecGenClosed.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpecGenClosed.lean#L60-L74

import Definitions.hex_18.hex_32.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueIsProperPf
import Definitions.hex_16.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpecGenClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.GluedCurveChartOverlaps

theorem LateralTheory.E.GluedCurveChartOverlaps.LeafGlueSep_of (hP : LeafGluePullback) (hC : LeafSpecGenClosed) :
    LateralTheory.E.LeafGlueIsProperPf.LeafGlueSep := by sorry
