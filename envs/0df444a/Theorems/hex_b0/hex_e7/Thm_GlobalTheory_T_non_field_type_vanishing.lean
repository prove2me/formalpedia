-- Prove2me | Theorems.hex_b0.hex_e7.Thm_GlobalTheory_T_non_field_type_vanishing
-- name    : GlobalTheory.T.non_field_type_vanishing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:16:12.966155+00:00
-- url     : https://prove2.me/theorems/b0e764b7-50ea-5ffc-94e4-dbe21313c3aa
-- title:
--   T: non field type vanishing
-- statement:
--   The T construction uses the non field type vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonFieldTypeVanishingStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonFieldTypeVanishingStatement.lean#L5-L6

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishing
import Definitions.hex_9c.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_NonFieldTypeVanishing
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.non_field_type_vanishing : GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.NonFieldTypeVanishing := by sorry
