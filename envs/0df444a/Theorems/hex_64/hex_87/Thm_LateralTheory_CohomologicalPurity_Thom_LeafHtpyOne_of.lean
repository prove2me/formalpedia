-- Prove2me | Theorems.hex_64.hex_87.Thm_LateralTheory_CohomologicalPurity_Thom_LeafHtpyOne_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafHtpyOne_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:31.785058+00:00
-- url     : https://prove2.me/theorems/6487c3d4-4548-53ad-8c0b-2497e336d693
-- title:
--   Thom: Leaf Htpy One of
-- statement:
--   The Thom construction uses the Leaf Htpy One of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L71-L78

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_3d.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyOnePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.LeafHtpyOne_of : LeafHtpyOne := by sorry
