-- Prove2me | Theorems.hex_77.hex_8d.Thm_GroundTheory_FunctionField_Divisor_finrank_L_le_of_le
-- name    : GroundTheory.FunctionField.Divisor.finrank_L_le_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:34:07.95532+00:00
-- url     : https://prove2.me/theorems/778d69a5-cbd9-4c88-8deb-de9ed67d6663
-- title:
--   Divisor: finrank L le of le
-- statement:
--   The Divisor construction uses the finrank L le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L322-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L322-L324

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor

theorem GroundTheory.FunctionField.Divisor.finrank_L_le_of_le {D E : Divisor k K} (hDE : D ≤ E) :
    (finrank k (L E) : ℤ) ≤ finrank k (L D) + deg E - deg D := by sorry
