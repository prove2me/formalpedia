-- Prove2me | Theorems.hex_9c.hex_3e.Thm_LateralTheory_CohomologicalPurity_Thom_LeafHtpyZero_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafHtpyZero_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:25.815269+00:00
-- url     : https://prove2.me/theorems/9c3ef638-050d-56c8-a50a-47bda993f5f5
-- title:
--   Thom: Leaf Htpy Zero of
-- statement:
--   The Thom construction uses the Leaf Htpy Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyZeroPf.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyZeroPf.lean#L28-L38

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_95.hex_80.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyZeroPf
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
open LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.LeafHtpyZero_of : LeafHtpyZero := by sorry
