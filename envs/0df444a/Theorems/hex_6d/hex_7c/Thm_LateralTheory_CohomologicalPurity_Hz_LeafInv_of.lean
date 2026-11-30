-- Prove2me | Theorems.hex_6d.hex_7c.Thm_LateralTheory_CohomologicalPurity_Hz_LeafInv_of
-- name    : LateralTheory.CohomologicalPurity.Hz.LeafInv_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:33:15.055456+00:00
-- url     : https://prove2.me/theorems/6d7c3c2b-92d1-5fa8-bf4f-002b10a755ee
-- title:
--   Hz: Leaf Inv of
-- statement:
--   The Hz construction uses the Leaf Inv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInvPf.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInvPf.lean#L45-L52

import Definitions.hex_a0.hex_b7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCut
import Definitions.hex_9e.hex_42.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A : Type} [CommRing A]

theorem LateralTheory.CohomologicalPurity.Hz.LeafInv_of : LeafInv := by sorry
