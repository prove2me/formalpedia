-- Prove2me | Theorems.hex_ba.hex_09.Thm_LateralTheory_CohomologicalPurity_Thom_LeafHtpy_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafHtpy_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:45.720381+00:00
-- url     : https://prove2.me/theorems/ba097775-61b6-569c-9934-c80b4f481ceb
-- title:
--   Thom: Leaf Htpy of
-- statement:
--   The Thom construction uses the Leaf Htpy of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyPf.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyPf.lean#L110-L116

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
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

theorem LateralTheory.CohomologicalPurity.Thom.LeafHtpy_of (hZ : LeafHtpyZero) (hO : LeafHtpyOne) (hMV : LeafHtpyMV) : LeafHtpy := by sorry
