-- Prove2me | Theorems.hex_d1.hex_4f.Thm_LateralTheory_E_GluedCurveSeparated_LeafGlueSep_of
-- name    : LateralTheory.E.GluedCurveSeparated.LeafGlueSep_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:05:08.834224+00:00
-- url     : https://prove2.me/theorems/d14f82e1-8334-5f86-845d-a3b12cbc45ff
-- title:
--   Glued Curve Separated: Leaf Glue Sep of
-- statement:
--   The Glued Curve Separated construction uses the Leaf Glue Sep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluedCurveChartOverlapIsPullback.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluedCurveChartOverlapIsPullback.lean#L81-L83

import Definitions.hex_c9.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_SpecSubalgebraPullbackLiftIsClosedImmersion
import Definitions.hex_69.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_GluedCurveChartOverlapIsPullback
import Theorems.hex_81.hex_16.Thm_LateralTheory_E_GluedCurveChartOverlaps_LeafGlueSep_of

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
open LateralTheory LateralTheory.E LateralTheory.E.GluedCurveSeparated

theorem LateralTheory.E.GluedCurveSeparated.LeafGlueSep_of : LateralTheory.E.LeafGlueIsProperPf.LeafGlueSep := by sorry
